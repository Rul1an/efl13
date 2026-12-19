module
public import EFL13.SixAnchors.DomainBase
public import EFL13.SixAnchors.Data05
@[expose] public section

namespace EFLSixAnchors

set_option maxHeartbeats 0 in
theorem activeOK05 : domainOK core05 active05 = true := by decide +kernel

theorem cover05 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core05, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) :
    ∀ a, F a → a ∈ active05 :=
  domainCover activeOK05 F lin fixed sizes

end EFLSixAnchors
