module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data04
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK04 : EFLSixAnchors.domainOK core04 active04 = true := by decide +kernel

theorem cover04 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core04, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core04) :
    ∀ a, F a → a ∈ active04 :=
  EFLSixAnchors.domainCover activeOK04 F lin fixed sizes

end EFLFiveAnchors
