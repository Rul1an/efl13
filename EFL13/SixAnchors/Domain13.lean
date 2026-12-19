module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data13
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK13 : domainOK core13 active13 = true := by decide +kernel

theorem cover13 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core13, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active13 :=
  domainCover activeOK13 F lin fixed sizes

end EFLSixAnchors
