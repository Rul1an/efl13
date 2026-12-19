module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data12
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK12 : domainOK core12 active12 = true := by decide +kernel

theorem cover12 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core12, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active12 :=
  domainCover activeOK12 F lin fixed sizes

end EFLSixAnchors
