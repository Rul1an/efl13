module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data06
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK06 : domainOK core06 active06 = true := by decide +kernel

theorem cover06 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core06, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active06 :=
  domainCover activeOK06 F lin fixed sizes

end EFLSixAnchors
