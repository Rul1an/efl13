module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data18
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK18 : domainOK core18 active18 = true := by decide +kernel

theorem cover18 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core18, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active18 :=
  domainCover activeOK18 F lin fixed sizes

end EFLSixAnchors
