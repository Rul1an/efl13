module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data12
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK12 : EFLSixAnchors.domainOK core12 active12 = true := by decide +kernel

theorem cover12 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core12, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core12) :
    ∀ a, F a → a ∈ active12 :=
  EFLSixAnchors.domainCover activeOK12 F lin fixed sizes

end EFLFiveAnchors
