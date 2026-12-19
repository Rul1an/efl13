module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data17
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK17 : domainOK core17 active17 = true := by decide +kernel

theorem cover17 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core17, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active17 :=
  domainCover activeOK17 F lin fixed sizes

end EFLSixAnchors
