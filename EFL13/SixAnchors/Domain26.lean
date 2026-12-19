module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data26
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK26 : domainOK core26 active26 = true := by decide +kernel

theorem cover26 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core26, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active26 :=
  domainCover activeOK26 F lin fixed sizes

end EFLSixAnchors
