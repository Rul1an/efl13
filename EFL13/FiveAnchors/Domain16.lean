module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data16
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK16 : EFLSixAnchors.domainOK core16 active16 = true := by decide +kernel

theorem cover16 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core16, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core16) :
    ∀ a, F a → a ∈ active16 :=
  EFLSixAnchors.domainCover activeOK16 F lin fixed sizes

end EFLFiveAnchors
