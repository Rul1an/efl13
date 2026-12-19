module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data21
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK21 : domainOK core21 active21 = true := by decide +kernel

theorem cover21 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core21, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active21 :=
  domainCover activeOK21 F lin fixed sizes

end EFLSixAnchors
