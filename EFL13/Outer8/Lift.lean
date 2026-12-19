module
public import EFL13.Outer8.Labels
public import EFL13.Rank5Local.RestColours
@[expose] public section
namespace EFLOuter8
open Finset EFLMask
def small (c : Fin 6) : LL.Line := (univ.filter (fun a : Fin 5 => a.val+1 = c.val)).image anchor
def top (m : Nat) := (decode 8 m).map outPoint
def lifted (m : Nat) (c : Fin 6) : LL.Line := top m ∪ small c

theorem small_empty : small 0 = ∅ := by decide +kernel
theorem finite_small : ∀ a : Fin 5, small ⟨a.val+1,by omega⟩ = {anchor a} := by decide +kernel
theorem small_base : ∀ c, small c ⊆ base := by decide +kernel
theorem top_out (b : Block) : Disjoint (b.map outPoint) base := by
  apply disjoint_left.mpr
  intro z h hz
  obtain ⟨x,_,rfl⟩ := mem_map.mp h
  exact (partition _).mp hz x rfl

theorem decode_lift : ∀ (m : Fin 256) (c : Fin 6), decode 13 ((m.val <<< 5) |||
    (if c.val = 0 then 0 else 1 <<< (c.val-1))) = lifted m.val c := by decide +kernel
theorem cross_decode : ∀ (a : Fin 5) (x : Fin 8), decode 13 ((1 <<< a.val) ||| (1 <<< (5+x.val))) =
    {anchor a,outPoint x} := by decide +kernel

theorem split_cut (M : LL.Line) : M = (cut outPoint M).map outPoint ∪ (M ∩ base) := by
  classical
  ext z
  constructor
  · intro zm
    by_cases zb : z ∈ base
    · exact mem_union_right _ (mem_inter.mpr ⟨zm,zb⟩)
    · have eq : ∃ x, outPoint x = z := by simpa [partition] using zb
      obtain ⟨x,rfl⟩ := eq
      exact mem_union_left _ (mem_map.mpr ⟨x,(mem_cut ..).mpr zm,rfl⟩)
  · intro h
    rcases mem_union.mp h with out | atBase
    · exact subset_cut_local out
    · exact (mem_inter.mp atBase).1
where
  subset_cut_local {z} (h : z ∈ (cut outPoint M).map outPoint) : z ∈ M := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    exact (mem_cut ..).mp hx

theorem anchor_digit {F : Finset LL.Line} (g : LL.Space F) (baseF : base ∈ F) {M : LL.Line}
    (m : M ∈ F) (ne : M ≠ base) : ∃ c : Fin 6, M ∩ base = small c := by
  have bound := g.linear M m base baseF ne
  by_cases empty : M ∩ base = ∅
  · exact ⟨0,empty.trans small_empty.symm⟩
  have one : (M ∩ base).card = 1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty);omega
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have zbase : z ∈ base := (mem_inter.mp (eq ▸ mem_singleton_self z : z ∈ M ∩ base)).2
  obtain ⟨a,_,rfl⟩ := mem_image.mp (anchors ▸ zbase)
  exact ⟨⟨a.val+1,by omega⟩,eq.trans (finite_small a).symm⟩

theorem unique_fibre {F : Finset LL.Line} (g : LL.Space F) {M N : LL.Line} (m : M ∈ F) (n : N ∈ F)
    {b : Block} (two : 2 ≤ b.card) (bm : b ⊆ cut outPoint M) (bn : b ⊆ cut outPoint N) : M = N := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  exact g.eq m n (outPoint.injective.ne ne) ((mem_cut ..).mp (bm hx)) ((mem_cut ..).mp (bm hy))
    ((mem_cut ..).mp (bn hx)) ((mem_cut ..).mp (bn hy))

theorem lifted_owner {F : Finset LL.Line} (g : LL.Space F) (baseF : base ∈ F) {space : List Nat}
    (proj : projected outPoint F = sys space)
    (m : Nat) (hm : m ∈ space) :
    ∃ c : Fin 6, lifted m c ∈ F ∧ ∀ M ∈ F, cut outPoint M = decode 8 m → M = lifted m c := by
  have mem : decode 8 m ∈ projected outPoint F := proj ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
  obtain ⟨appears,two⟩ := mem_filter.mp mem
  obtain ⟨M,mf,eq⟩ := mem_image.mp appears
  have empty : cut outPoint base = ∅ := by decide +kernel
  have ne : M ≠ base := by rintro rfl;rw [empty] at eq;rw [← eq] at two;simp at two
  obtain ⟨c,hc⟩ := anchor_digit g baseF mf ne
  have geq : M = lifted m c := (split_cut M).trans (by rw [eq,hc];rfl)
  refine ⟨c,geq ▸ mf,?_⟩
  intro N nf n
  exact (unique_fibre g nf mf two n.symm.subset eq.symm.subset).trans geq

def pack (space : List Nat) (key : Nat → Fin 6) : Nat := match space with
  | [] => 0
  | m::ms => (key m).val + 6*pack ms key
theorem attach_pack (space : List Nat) (key : Nat → Fin 6) :
    EFLRestColours.attach space (pack space key) = space.map (fun m => (m,(key m).val)) := by
  induction space with
  | nil => rfl
  | cons m ms ih =>
    simp only [pack,EFLRestColours.attach,List.map_cons]
    have h := (key m).isLt
    have d : ((key m).val + 6 * pack ms key) / 6 = pack ms key := by omega
    have r : ((key m).val + 6 * pack ms key) % 6 = (key m).val := by omega
    rw [r,d,ih]
end EFLOuter8
