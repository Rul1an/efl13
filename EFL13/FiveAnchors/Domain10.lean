module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data10
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK10 : domainWithoutOtherQuadsOK core10 active10 = true := by decide +kernel

theorem cover10 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core10, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core10) :
    ∀ a, F a → a ∈ active10 :=
  domainWithoutOtherQuadsCover activeOK10 F lin fixed sizes onlyCoreQuads

end EFLFiveAnchors
