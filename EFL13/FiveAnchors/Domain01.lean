module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data01
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK01 : domainWithoutOtherQuadsOK core01 active01 = true := by decide +kernel

theorem cover01 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core01, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core01) :
    ∀ a, F a → a ∈ active01 :=
  domainWithoutOtherQuadsCover activeOK01 F lin fixed sizes onlyCoreQuads

end EFLFiveAnchors
