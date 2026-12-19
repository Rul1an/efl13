module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data08
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK08 : EFLSixAnchors.domainOK core08 active08 = true := by decide +kernel

theorem cover08 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core08, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core08) :
    ∀ a, F a → a ∈ active08 :=
  EFLSixAnchors.domainCover activeOK08 F lin fixed sizes

end EFLFiveAnchors
