module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data07
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK07 : EFLSixAnchors.domainOK core07 active07 = true := by decide +kernel

theorem cover07 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core07, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core07) :
    ∀ a, F a → a ∈ active07 :=
  EFLSixAnchors.domainCover activeOK07 F lin fixed sizes

end EFLFiveAnchors
