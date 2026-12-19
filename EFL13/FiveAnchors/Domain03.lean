module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data03
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK03 : EFLSixAnchors.domainOK core03 active03 = true := by decide +kernel

theorem cover03 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core03, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core03) :
    ∀ a, F a → a ∈ active03 :=
  EFLSixAnchors.domainCover activeOK03 F lin fixed sizes

end EFLFiveAnchors
