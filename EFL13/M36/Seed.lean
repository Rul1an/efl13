module
public import EFL13.M36.Rows
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap TutteLean EFL13TriplePalette

/-- Keep two whole colours available to pair matchings after prescribing one overlap. -/
theorem one_seed {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    (few : (T Q).card ≤ 21) {x y : Fin 13} (ne : x ≠ y) (edge : ({x,y} : EFL13Geometry.Line) ∈ P Q)
    (apos : 0 < (thru (T Q) x).card) (bfour : 4 ≤ (thru (T Q) y).card) :
    ∃ c, Valid (T Q) c ∧ PairFib (T Q) c ∧ (∀ L ∈ T Q, c L < 11) ∧ Shared (T Q) c x y := by
  classical
  let T' := T Q
  have tri (L) (l : L ∈ T') : L.card = 3 := le_antisymm (rk _ (mem_filter.mp l).1) (mem_filter.mp l).2
  obtain ⟨A,a,B,b,xa,yb,ab⟩ := choose_overlap (F := Q) (T := T') ⟨g.size,g.linear,g.cover⟩ (filter_subset _ _) tri ne
    (mem_filter.mp edge).1 apos bfour
  let C : Family := {A,B}
  let R := T' \ C
  have ra : R ⊆ T' := sdiff_subset
  have ii : R ⊆ T'.erase A := by
    intro L l
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp l).2 (h ▸ mem_insert_self _ _),(mem_sdiff.mp l).1⟩
  have sm : R.card ≤ 20 := by
    have d := card_le_card ii
    rw [card_erase_of_mem a] at d
    change T'.card ≤ 21 at few
    omega
  obtain ⟨p,pc,pf⟩ := triples_paired 10 (by decide) R
    (fun L l M m => g.linear L (mem_filter.mp (ra l)).1 M (mem_filter.mp (ra m)).1) (fun L l => tri L (ra l)) sm
  let c (L : EFL13Geometry.Line) := if l : L ∈ R then (p ⟨L,l⟩).val else 10
  have regular (L) (l : L ∈ R) : c L = (p ⟨L,l⟩).val := dite_eq_left l
  have mark (L) (l : L ∈ C) : c L = 10 := dite_eq_right (fun k => (mem_sdiff.mp k).2 l)
  have short (L) : c L < 11 := by by_cases l : L ∈ R; exact (regular L l) ▸ (p ⟨L,l⟩).isLt.trans (by decide); simp [c,l]
  have leftover (L) (l : L ∈ T') (r : L ∉ R) : L ∈ C := by
    by_contra n; exact r (mem_sdiff.mpr ⟨l,n⟩)
  have sameSide {L M} (e : c L = c M) : L ∈ R ↔ M ∈ R := by
    constructor
    · intro l
      by_contra m
      have h := (p ⟨L,l⟩).isLt
      rw [regular L l,show c M = 10 from dite_eq_right m] at e
      omega
    · intro m
      by_contra l
      have h := (p ⟨M,m⟩).isLt
      rw [regular M m,show c L = 10 from dite_eq_right l] at e
      omega
  refine ⟨c,⟨fun L _ => (short L).trans (by decide),?_⟩,?_,fun L _ => short L,?_⟩
  · intro L l M m ne hit eq
    by_cases h : L ∈ R
    · have h' := (sameSide eq).mp h
      have d := (pc ⟨L,h⟩ ⟨M,h'⟩ (fun e => ne (congrArg Subtype.val e))
        (Fin.ext ((regular L h).symm.trans (eq.trans (regular M h'))))).2
      exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp d)
    · have l' := leftover L l h
      have m' := leftover M m (fun r => h ((sameSide eq).mpr r))
      simp only [C,mem_insert,mem_singleton] at l' m'
      rcases l' with rfl | rfl <;> rcases m' with rfl | rfl <;> first
      | exact ne rfl
      | exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp ab)
      | exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp ab.symm)
  · intro L l M m Z z eq ez
    by_cases h : L ∈ R
    · have h' := (sameSide eq).mp h
      have h'' := (sameSide ez).mp h
      rcases pf ⟨L,h⟩ ⟨M,h'⟩ ⟨Z,h''⟩ (Fin.ext ((regular L h).symm.trans (eq.trans (regular M h'))))
        (Fin.ext ((regular L h).symm.trans (ez.trans (regular Z h'')))) with e | e | e <;>
        first | exact Or.inl (congrArg Subtype.val e) | exact Or.inr (Or.inl (congrArg Subtype.val e)) | exact Or.inr (Or.inr (congrArg Subtype.val e))
    · have a₁ := leftover L l h
      have a₂ := leftover M m (fun r => h ((sameSide eq).mpr r))
      have a₃ := leftover Z z (fun r => h ((sameSide ez).mpr r))
      simp only [C,mem_insert,mem_singleton] at a₁ a₂ a₃
      rcases a₁ with rfl | rfl <;> rcases a₂ with rfl | rfl <;> rcases a₃ with rfl | rfl <;> simp_all
  · exact ⟨A,a,B,b,xa,yb,(mark A (mem_insert_self _ _)).trans (mark B (mem_insert_of_mem (mem_singleton_self _))).symm⟩
end EFLM36Star
