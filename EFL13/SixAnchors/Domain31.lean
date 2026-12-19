module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data31
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK31 : domainOK core31 active31 = true := by decide +kernel

theorem cover31 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core31, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active31 :=
  domainCover activeOK31 F lin fixed sizes

end EFLSixAnchors
