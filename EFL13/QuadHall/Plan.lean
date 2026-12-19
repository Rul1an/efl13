module
public import EFL13.QuadHall.Fold
@[expose] public section
namespace EFLQuadHall
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star
attribute [local instance 2500] Finset.decidableDforallFinset

structure Plan where
  edges : List Edge
  fixed : List Edge
  tag : Edge
  stars : List (Fin 13)

def Plan.ok (p : Plan) : Bool :=
  let D := family p.edges
  let U := EFLMixedPairs.oddSites D
  let R := family p.fixed
  let P := D ∪ U.powersetCard 2
  (decide (R ⊆ U.powersetCard 2 ∧ U ⊆ R.biUnion id ∧ Disjoint D R) && matching R) &&
    wellPlaced P p.tag 0 && targetRows P D (gainAt [p.tag]) R p.stars

theorem Plan.sound {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    {U : EFL13Geometry.Line} (one : Q.filter (·.card = 4) = {U}) (few : (Q.filter (·.card = 3)).card ≤ 21)
    (p : Plan) (de : EFLMixedPairs.pairs Q = family p.edges) (ok : p.ok = true) :
    EFL13Completion.Colorable Q := by
  let R := family p.fixed
  let D := family p.edges
  have eqU : EFLMixedPairs.oddSites D = U := by
    change EFLMixedPairs.oddSites (family p.edges) = U
    rw [← de]
    exact EFLMixedPairs.quad_is_odd g cap one
  obtain ⟨mid,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre,tag⟩ := Bool.and_eq_true_iff.mp mid
  obtain ⟨structural,m⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨sub,cover,sep⟩ := (of_decide_eq_true structural : R ⊆ (EFLMixedPairs.oddSites D).powersetCard 2 ∧
    EFLMixedPairs.oddSites D ⊆ R.biUnion id ∧ Disjoint D R)
  exact fold_plan g cap one few de (eqU ▸ sub) m (eqU ▸ cover) sep p.tag (eqU ▸ tag) p.stars (eqU ▸ rest)
end EFLQuadHall
