module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data19
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK19 : domainOK core19 active19 = true := by decide +kernel

theorem cover19 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core19, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active19 :=
  domainCover activeOK19 F lin fixed sizes

end EFLSixAnchors
