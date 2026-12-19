module
public import EFL13.M33Three.CoreOrbit
@[expose] public section

namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue Finset

/-- Pair completion permits an exhaustive, positive branch even for CoreSol, whose
families need not originally cover all pairs. -/
theorem coreSol_of_covers {S : Family}
    (exactCase : ∀ Q : Family, Linear Q → Covers Q → (∀ L ∈ Q, 2 ≤ L.card) →
        S ⊆ Q → (∀ L ∈ Q, 4 ≤ L.card → L ∈ S) → Colorable Q) : CoreSol S := by
  intro Q lin size req big
  apply of_completion
  apply exactCase _ (linear_completion lin) (covers_completion Q) (length_completion size)
      (req.trans (subset_completion Q))
  intro L hL large
  rcases mem_union.mp hL with old | new
  · exact big L old large
  · have := (mem_missing.mp new).1
    omega

/-- Every new line in a child contains the marked pair, is short unless
already fixed, and is compatible with every fixed line. -/
def pairChoices (S : Family) (x y : Fin 13) : Family :=
  univ.filter fun L => x ∈ L ∧ y ∈ L ∧ (L ∈ S ∨ L.card ≤ 3) ∧
    ∀ A ∈ S, L = A ∨ (L ∩ A).card ≤ 1

theorem coreSol_pair_branch {S : Family} {x y : Fin 13} (ne : x ≠ y)
    (all : ∀ L ∈ pairChoices S x y, CoreSol (insert L S)) : CoreSol S := by
  apply coreSol_of_covers
  intro Q lin cov size req big
  obtain ⟨L, hL, hx, hy⟩ := cov x y ne
  have candidate : L ∈ pairChoices S x y := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,hx,hy,?_,?_⟩
    · by_cases s : L.card ≤ 3
      · exact Or.inr s
      · exact Or.inl (big L hL (by omega))
    · intro A hA
      by_cases e : L = A
      · exact Or.inl e
      · exact Or.inr (lin L hL A (req hA) e)
  exact all L candidate Q lin size (insert_subset hL req)
    (fun A hA large => mem_insert_of_mem (big A hA large))

end EFL13M33Three
