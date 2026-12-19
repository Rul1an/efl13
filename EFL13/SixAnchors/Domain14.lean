module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data14
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK14 : domainOK core14 active14 = true := by decide +kernel

theorem cover14 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core14, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active14 :=
  domainCover activeOK14 F lin fixed sizes

end EFLSixAnchors
