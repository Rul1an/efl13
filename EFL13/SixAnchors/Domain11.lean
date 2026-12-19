module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data11
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK11 : domainOK core11 active11 = true := by decide +kernel

theorem cover11 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core11, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active11 :=
  domainCover activeOK11 F lin fixed sizes

end EFLSixAnchors
