module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data05
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK05 : domainWithoutOtherQuadsOK core05 active05 = true := by decide +kernel

theorem cover05 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core05, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core05) :
    ∀ a, F a → a ∈ active05 :=
  domainWithoutOtherQuadsCover activeOK05 F lin fixed sizes onlyCoreQuads

end EFLFiveAnchors
