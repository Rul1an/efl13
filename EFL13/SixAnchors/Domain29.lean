module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data29
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK29 : domainOK core29 active29 = true := by decide +kernel

theorem cover29 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core29, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active29 :=
  domainCover activeOK29 F lin fixed sizes

end EFLSixAnchors
