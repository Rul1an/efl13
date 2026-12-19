module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data11
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK11 : EFLSixAnchors.domainOK core11 active11 = true := by decide +kernel

theorem cover11 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core11, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core11) :
    ∀ a, F a → a ∈ active11 :=
  EFLSixAnchors.domainCover activeOK11 F lin fixed sizes

end EFLFiveAnchors
