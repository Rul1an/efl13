module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data13
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK13 : EFLSixAnchors.domainOK core13 active13 = true := by decide +kernel

theorem cover13 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core13, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core13) :
    ∀ a, F a → a ∈ active13 :=
  EFLSixAnchors.domainCover activeOK13 F lin fixed sizes

end EFLFiveAnchors
