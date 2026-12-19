module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data30
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK30 : domainOK core30 active30 = true := by decide +kernel

theorem cover30 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core30, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active30 :=
  domainCover activeOK30 F lin fixed sizes

end EFLSixAnchors
