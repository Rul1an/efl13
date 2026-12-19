module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data06
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK06 : domainWithoutOtherQuadsOK core06 active06 = true := by decide +kernel

theorem cover06 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core06, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core06) :
    ∀ a, F a → a ∈ active06 :=
  domainWithoutOtherQuadsCover activeOK06 F lin fixed sizes onlyCoreQuads

end EFLFiveAnchors
