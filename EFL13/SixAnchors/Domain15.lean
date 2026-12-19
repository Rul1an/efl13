module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data15
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK15 : domainOK core15 active15 = true := by decide +kernel

theorem cover15 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core15, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active15 :=
  domainCover activeOK15 F lin fixed sizes

end EFLSixAnchors
