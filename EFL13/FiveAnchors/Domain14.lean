module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data14
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK14 : EFLSixAnchors.domainOK core14 active14 = true := by decide +kernel

theorem cover14 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core14, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core14) :
    ∀ a, F a → a ∈ active14 :=
  EFLSixAnchors.domainCover activeOK14 F lin fixed sizes

end EFLFiveAnchors
