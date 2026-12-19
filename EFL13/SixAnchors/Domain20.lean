module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data20
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK20 : domainOK core20 active20 = true := by decide +kernel

theorem cover20 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core20, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active20 :=
  domainCover activeOK20 F lin fixed sizes

end EFLSixAnchors
