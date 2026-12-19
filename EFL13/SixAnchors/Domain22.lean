module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data22
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK22 : domainOK core22 active22 = true := by decide +kernel

theorem cover22 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core22, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active22 :=
  domainCover activeOK22 F lin fixed sizes

end EFLSixAnchors
