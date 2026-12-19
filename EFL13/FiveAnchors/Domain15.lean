module
public import EFL13.FiveAnchors.DomainBase
public import EFL13.FiveAnchors.Data15
@[expose] public section

namespace EFLFiveAnchors

set_option maxHeartbeats 0 in
theorem activeOK15 : EFLSixAnchors.domainOK core15 active15 = true := by decide +kernel

theorem cover15 (F : Nat → Prop) (lin : EFLTree.Linear 13 F)
    (fixed : ∀ a ∈ core15, F a)
    (sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a)
    (_onlyCoreQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ core15) :
    ∀ a, F a → a ∈ active15 :=
  EFLSixAnchors.domainCover activeOK15 F lin fixed sizes

end EFLFiveAnchors
