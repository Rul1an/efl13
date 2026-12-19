module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data16
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK16 : domainOK core16 active16 = true := by decide +kernel

theorem cover16 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core16, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active16 :=
  domainCover activeOK16 F lin fixed sizes

end EFLSixAnchors
