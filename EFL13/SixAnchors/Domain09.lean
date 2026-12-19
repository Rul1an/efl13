module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data09
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK09 : domainOK core09 active09 = true := by decide +kernel

theorem cover09 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core09, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active09 :=
  domainCover activeOK09 F lin fixed sizes

end EFLSixAnchors
