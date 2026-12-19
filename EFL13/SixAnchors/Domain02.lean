module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data02
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK02 : domainOK core02 active02 = true := by decide +kernel

theorem cover02 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core02, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active02 :=
  domainCover activeOK02 F lin fixed sizes

end EFLSixAnchors
