module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data04
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK04 : domainOK core04 active04 = true := by decide +kernel

theorem cover04 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core04, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active04 :=
  domainCover activeOK04 F lin fixed sizes

end EFLSixAnchors
