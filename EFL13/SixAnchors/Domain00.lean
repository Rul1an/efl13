module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data00
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK00 : domainOK core00 active00 = true := by decide +kernel

theorem cover00 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core00, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active00 :=
  domainCover activeOK00 F lin fixed sizes

end EFLSixAnchors
