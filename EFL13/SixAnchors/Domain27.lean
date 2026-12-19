module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data27
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK27 : domainOK core27 active27 = true := by decide +kernel

theorem cover27 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core27, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active27 :=
  domainCover activeOK27 F lin fixed sizes

end EFLSixAnchors
