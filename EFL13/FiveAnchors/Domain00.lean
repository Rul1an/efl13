module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data00
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK00 : domainWithoutOtherQuadsOK core00 active00 = true := by decide +kernel

theorem cover00 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core00, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core00) :
    ∀ a, F a → a ∈ active00 :=
  domainWithoutOtherQuadsCover activeOK00 F lin fixed sizes onlyCoreQuads

end EFLFiveAnchors
