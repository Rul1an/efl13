module
public import EFL13.SixAnchors.RowBase
@[expose] public section

namespace EFLFiveAnchors

def RowColorable (c : Nat) : Prop :=
  ∀ F : Nat → Prop, EFLTree.Linear 13 F →
    (∀ a ∈ EFLOuter.unpack 16 c, F a) →
    (∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) →
    (∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ EFLOuter.unpack 16 c) →
    EFLTree.Colourable 13 13 F

end EFLFiveAnchors
