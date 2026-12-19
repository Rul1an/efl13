module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data07
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK07 : domainOK core07 active07 = true := by decide +kernel

theorem cover07 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core07, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active07 :=
  domainCover activeOK07 F lin fixed sizes

end EFLSixAnchors
