module
public import EFL13.Decode
@[expose] public section
namespace EFLOuter8
open Finset EFLMask
abbrev Pt := Fin 8
abbrev Block := Finset Pt
abbrev System := Finset Block
def sys (ls : List Nat) : System := (ls.map (decode 8)).toFinset
def move (p : Equiv.Perm Pt) (S : System) : System := S.image (fun b => b.map p.toEmbedding)
def legal (S : System) (b : Block) : Prop :=
  (b.card = 3 ∨ b.card = 4) ∧ ∀ c ∈ S, (c ∩ b).card ≤ 1
instance (S : System) (b : Block) : Decidable (legal S b) := by unfold legal;infer_instance
def Packing (S : System) : Prop := (∀ b ∈ S, b.card = 3 ∨ b.card = 4) ∧
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1
def word : List (Pt × Pt) → Equiv.Perm Pt
  | [] => Equiv.refl _
  | (a,b) :: l => (Equiv.swap a b).trans (word l)
abbrev Atlas := List (List Nat)
structure Step where
  mask : Nat
  dest : Nat
  swaps : List (Pt × Pt)
def check (atlas : Atlas) (s : List Nat) (ws : List Step) : Bool :=
  (List.range 256).all fun k =>
    let b := decode 8 k
    !decide (legal (sys s) b) || ws.any (fun w => w.mask == k && decide (w.dest < atlas.length) &&
      decide (move (word w.swaps) (insert b (sys s)) = sys (atlas[w.dest]?.getD [])))

theorem check_sound {atlas : Atlas} {s : List Nat} {ws : List Step} (ok : check atlas s ws = true)
    (b : Block) (leg : legal (sys s) b) :
    ∃ (p : Equiv.Perm Pt), ∃ r ∈ atlas, move p (insert b (sys s)) = sys r := by
  have bound : mask b < 256 := mask_lt b
  have h := List.all_eq_true.mp ok (mask b) (List.mem_range.mpr bound)
  simp only [decode_mask,leg,decide_true,Bool.not_true,Bool.false_or] at h
  obtain ⟨w,_,v⟩ := List.any_eq_true.mp h
  obtain ⟨pre,e⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨_,i⟩ := Bool.and_eq_true_iff.mp pre
  have idx : w.dest < atlas.length := of_decide_eq_true i
  exact ⟨word w.swaps,atlas[w.dest],List.getElem_mem _,by simpa [idx] using of_decide_eq_true e⟩

theorem classify (atlas : Atlas) (empty : [] ∈ atlas)
    (steps : ∀ s ∈ atlas, ∀ b, legal (sys s) b →
      ∃ (p : Equiv.Perm Pt), ∃ r ∈ atlas, move p (insert b (sys s)) = sys r)
    (S : System) (h : Packing S) : ∃ (p : Equiv.Perm Pt), ∃ r ∈ atlas, move p S = sys r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,[],empty,by simp [move,sys]⟩
  | @insert b S fresh ih =>
    have inc : S ⊆ insert b S := subset_insert _ _
    have hs : Packing S := ⟨fun a m => h.1 _ (inc m),fun a m c n => h.2 _ (inc m) _ (inc n)⟩
    obtain ⟨p,s,mem,eq⟩ := ih hs
    let B := b.map p.toEmbedding
    have leg : legal (sys s) B := by
      constructor
      · simpa [B] using h.1 b (mem_insert_self _ _)
      · rw [← eq]
        intro c cm
        obtain ⟨a,am,rfl⟩ := mem_image.mp cm
        have ne : a ≠ b := fun he => fresh (he ▸ am)
        simpa [B,← map_inter] using h.2 a (inc am) b (mem_insert_self _ _) ne
    obtain ⟨q,r,rm,result⟩ := steps s mem B leg
    refine ⟨p.trans q,r,rm,?_⟩
    rw [← result,← eq]
    ext c
    simp [move,B,Finset.image_image,Finset.map_map,Function.comp_def,Equiv.trans_toEmbedding]
end EFLOuter8
