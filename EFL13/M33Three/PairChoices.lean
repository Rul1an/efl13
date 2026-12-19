module
public import EFL13.M33Three.PairBranch
@[expose] public section

namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue Finset

def shortPairOptions (x y : Fin 13) : Family :=
  univ.image fun z => insert z {x,y}

theorem mem_shortPairOptions {x y : Fin 13} (ne : x ≠ y) {L : Line}
    (hx : x ∈ L) (hy : y ∈ L) (small : L.card ≤ 3) : L ∈ shortPairOptions x y := by
  let p : Line := {x,y}
  have sub : p ⊆ L := insert_subset hx (singleton_subset_iff.mpr hy)
  have size : p.card = 2 := by simp [p, ne]
  by_cases eq : p = L
  · exact mem_image.mpr ⟨x, mem_univ _, by simpa only [insert_idem] using eq⟩
  · have lt := card_lt_card (ssubset_of_subset_of_ne sub eq)
    have one : (L \ p).card = 1 := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨z, hz⟩ := card_eq_one.mp one
    exact mem_image.mpr ⟨z,mem_univ _, by
      change insert z p = L
      rw [← singleton_union, ← hz, sdiff_union_of_subset sub]⟩

def finitePairChoices (S : Family) (x y : Fin 13) : Family :=
  (S ∪ shortPairOptions x y).filter fun L => x ∈ L ∧ y ∈ L ∧
    ∀ A ∈ S, L = A ∨ (L ∩ A).card ≤ 1

theorem finite_pair_branch {S : Family} {x y : Fin 13} (ne : x ≠ y)
    (all : ∀ L ∈ finitePairChoices S x y, CoreSol (insert L S)) : CoreSol S := by
  apply coreSol_pair_branch ne
  intro L h
  obtain ⟨_, hx, hy, cases, compat⟩ := mem_filter.mp h
  apply all L (mem_filter.mpr ⟨?_,hx,hy,compat⟩)
  rcases cases with old | small
  · exact mem_union_left _ old
  · exact mem_union_right _ (mem_shortPairOptions ne hx hy small)

end EFL13M33Three
