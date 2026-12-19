module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data17
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK17 : EFLSixAnchors.domainOK core17 active17 = true := by decide +kernel

theorem cover17 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core17, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core17) :
    ∀ a, F a → a ∈ active17 :=
  EFLSixAnchors.domainCover activeOK17 F lin fixed sizes

end EFLFiveAnchors
