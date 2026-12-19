module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data02
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK02 : EFLSixAnchors.domainOK core02 active02 = true := by decide +kernel

theorem cover02 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core02, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core02) :
    ∀ a, F a → a ∈ active02 :=
  EFLSixAnchors.domainCover activeOK02 F lin fixed sizes

end EFLFiveAnchors
