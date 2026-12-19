module
public import Mathlib.Data.Nat.Bits
public import EFL13.M33Three.ExtraPaletteMany
public import EFL13.M33Three.ExtraPaletteOne
@[expose] public section

namespace EFL13M33Three.Triangle
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Finset

/-- Colour 13 denotes that this plan offers no colour for the candidate. -/
structure Plan where
  base : List Entry
  paint : Array Nat

def chosen (p : Plan) (i : Nat) := p.paint[i]?.getD 13

def valid (core : List Nat) (xs : Array Nat) (p : Plan) : Bool :=
  batchOK core ⟨p.base,[]⟩ && (List.range xs.size).all (fun i =>
    if h : chosen p i < 13 then allowed p.base xs[i]! ⟨chosen p i,h⟩ else true)

def accepts (xs : Array Nat) (i j : Nat) (p : Plan) : Bool :=
  decide (chosen p i < 13) && decide (chosen p j < 13) &&
    (chosen p i != chosen p j || xs[i]! &&& xs[j]! == 0)

def pack {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | a :: as => Nat.bit (f a) (pack f as)

private theorem unpack {α : Type} (f : α → Bool) (ps : List α) (i : Nat)
    (h : (pack f ps).testBit i = true) : ∃ p, ps[i]?=some p ∧ f p=true := by
  induction ps generalizing i with
  | nil => simp [pack] at h
  | cons p tail ih =>
    cases i with
    | zero => exact ⟨p,rfl,(Nat.testBit_bit_zero _ _).symm.trans h⟩
    | succ i =>
      exact ih i ((Nat.testBit_bit_succ _ _ _).symm.trans h)

theorem common_plan {α : Type} (ps : List α) (f g h : α → Bool)
    (hit : pack f ps &&& pack g ps &&& pack h ps ≠ 0) :
    ∃ p ∈ ps, f p=true ∧ g p=true ∧ h p=true := by
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hit
  simp only [Nat.testBit_and,Bool.and_eq_true] at hi
  obtain ⟨p,ep,fp⟩ := unpack f ps i hi.1.1
  obtain ⟨q,eq,gq⟩ := unpack g ps i hi.1.2
  obtain ⟨r,er,hr⟩ := unpack h ps i hi.2
  rw [ep] at eq er
  cases eq
  cases er
  exact ⟨p,List.mem_of_getElem? ep,fp,gq,hr⟩

def Hit (ps : List Plan) (xs : Array Nat) (i j k : Nat) : Prop :=
  pack (accepts xs i j) ps &&& pack (accepts xs i k) ps &&& pack (accepts xs j k) ps ≠ 0

def ThreeSol (core : List Nat) := ∀ D : Family, D.card=3 → D ⊆ decoded (potential core) →
  Linear D → ∀ P : Family, Linear P → (∀ L ∈ P, 2≤L.card) → decoded core ⊆ P →
    (∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ D) → Colorable P

theorem solve {core : List Nat} (xs : Array Nat) (ps : List Plan) (cov : potential core=xs.toList)
    (ok : ∀ p ∈ ps, valid core xs p=true)
    (hit : ∀ i j k : Fin xs.size,
      (line xs[i.val]! ∩ line xs[j.val]!).card ≤ 1 →
      (line xs[i.val]! ∩ line xs[k.val]!).card ≤ 1 →
      (line xs[j.val]! ∩ line xs[k.val]!).card ≤ 1 → Hit ps xs i j k) : ThreeSol core := by
  intro D size sub ld Q lin sz inc long
  obtain ⟨A,B,C,ab,ac,bc,dom⟩ := card_eq_three.mp size
  have idx (L : Line) (mem : L ∈ D) : ∃ i : Fin xs.size, line xs[i.val]! = L := by
    obtain ⟨t,tin,eq⟩ := mem_image.mp (sub mem)
    have ht := List.mem_toFinset.mp tin
    rw [cov] at ht
    obtain ⟨i,hi,et⟩ := List.getElem_of_mem ht
    have bound : i<xs.size := by simpa using hi
    refine ⟨⟨i,bound⟩,?_⟩
    simpa [getElem!_pos xs i bound] using
      (congrArg line et).trans eq
  have am : A ∈ D := dom ▸ mem_insert_self _ _
  have bm : B ∈ D := dom ▸ mem_insert_of_mem (mem_insert_self _ _)
  have cm : C ∈ D := dom ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨i,ei⟩ := idx A am
  obtain ⟨j,ej⟩ := idx B bm
  obtain ⟨k,ek⟩ := idx C cm
  have hh := hit i j k (by rw [ei,ej]; exact ld _ am _ bm ab)
    (by rw [ei,ek]; exact ld _ am _ cm ac) (by rw [ej,ek]; exact ld _ bm _ cm bc)
  obtain ⟨p,hp,pij,pik,pjk⟩ := common_plan _ _ _ _ hh
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at pij pik pjk
  let ci : Fin 13 := ⟨_,pij.1.1⟩
  let cj : Fin 13 := ⟨_,pij.1.2⟩
  let ck : Fin 13 := ⟨_,pik.1.2⟩
  let es : List Entry := [(xs[i.val]!,ci),(xs[j.val]!,cj),(xs[k.val]!,ck)]
  have check := Bool.and_eq_true_iff.mp (ok p hp)
  have allow (a : Fin xs.size) (h : chosen p a < 13) : allowed p.base xs[a.val]! ⟨_,h⟩=true := by
    simpa [h] using List.all_eq_true.mp check.2 a.val (List.mem_range.mpr a.isLt)
  have base := check.1
  simp only [batchOK,Bool.and_eq_true,beq_iff_eq] at base
  have cover : onBook p.base=completion (decoded core) := by
    rw [← MaskCompletion.physical]
    exact congrArg (fun S : Finset Nat => S.image line) base.1.1.2
  have exdom : onBook es = D := by
    calc
      _ = {line xs[i.val]!,line xs[j.val]!,line xs[k.val]!} := by simp [es,onBook,decoded]
      _ = D := by rw [ei,ej,ek,dom]
  refine from_two_books p.base es base.1.1.1 ?_ ?_ ?_ lin ?_
  · have symm (a b : Nat) (c d : Fin 13) (v : c.val ≠ d.val ∨ a &&& b=0) :
        (c != d || a == b || a &&& b == 0)=true ∧ (d != c || b == a || b &&& a == 0)=true := by
      rcases v with v|v
      · have diff : c≠d := fun eq => v (congrArg Fin.val eq)
        simp [diff,Ne.symm diff]
      · simp [v,Nat.and_comm b a]
    have x := symm _ _ ci cj pij.2
    have y := symm _ _ ci ck pik.2
    have z := symm _ _ cj ck pjk.2
    simp at x y z
    simp [correct,es]
    exact ⟨⟨x.1,y.1⟩,⟨x.2,z.1⟩,y.2,z.2⟩
  · intro L hl
    obtain ⟨v,hv,rfl⟩ := row_mem hl
    exact of_decide_eq_true (List.all_eq_true.mp base.1.2 v hv)
  · intro r hr
    simp only [es,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact allow i _
    · exact allow j _
    · exact allow k _
  · rw [exdom,cover]
    exact fun L h e => retained lin sz inc long h e
end EFL13M33Three.Triangle
