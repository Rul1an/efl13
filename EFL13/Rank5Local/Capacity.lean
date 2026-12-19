module
public import EFL13.Rank5Local.M0
public import EFL13.Rank5Local.Select
@[expose] public section

namespace EFLRank5Local
open Finset

/-- A real exterior linear space has a lexicographically minimal pair and a legal
M0 for which every missing anchor cell already satisfies the uncorrected bound 7. -/
theorem exterior_capacity (S : ExteriorLines) (anc : AnchorMark)
    (size : ∀ L ∈ S, 2 ≤ L.card)
    (lin : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → (L ∩ K).card ≤ 1)
    (covers : ∀ z y : Fin 8, z ≠ y → ∃ D ∈ S, z ∈ D ∧ y ∈ D)
    (apart : ∀ L ∈ S, ∀ K ∈ S, L ≠ K → ∀ a,
      anc L = some a → anc K = some a → Disjoint L K) :
    ∃ (u v : Fin 8), u ≠ v ∧
      (∀ x y, x ≠ y → (incidenceAnchors S anc u).card + (incidenceAnchors S anc v).card ≤
        (incidenceAnchors S anc x).card + (incidenceAnchors S anc y).card) ∧
      (∃ base ∈ S, u ∈ base ∧ v ∈ base ∧ ∃ M, M0Valid S anc u v base M) ∧
      hot (incidenceAnchors S anc) (incidenceOutside S anc) (incidenceR₂ S anc) u v = ∅ ∧
      ∀ y, y ≠ u → y ≠ v → ∀ a, a ∉ incidenceAnchors S anc y →
        incidenceR₂ S anc u v a + incidenceOutside S anc y ≤ 7 := by
  obtain ⟨u,v,uv,least,tie⟩ := select_pair
    (fun x y => (incidenceAnchors S anc x).card + (incidenceAnchors S anc y).card)
    (fun x y => (hot (incidenceAnchors S anc) (incidenceOutside S anc) (incidenceR₂ S anc) x y).card)
  exact ⟨u,v,uv,least,exists_valid_m0 (by decide) size lin covers apart uv,
    incidence_cold S anc size lin apart u v uv least tie⟩

end EFLRank5Local
