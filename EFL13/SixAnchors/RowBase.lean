module
public import EFL13.SixAnchors.AnchorColor
@[expose] public section

namespace EFLSixAnchors

def RowColorable (c : Nat) : Prop :=
  ∀ F : Nat → Prop, EFLTree.Linear 13 F →
    (∀ a ∈ EFLOuter.unpack 16 c, F a) →
    (∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) →
    EFLTree.Colourable 13 13 F

theorem transfer_core {core packed : List Nat} (h : core.all (· ∈ packed) = true)
    {F : Nat → Prop} (fixed : ∀ a ∈ packed, F a) : ∀ a ∈ core, F a := by
  intro a ha
  exact fixed a (of_decide_eq_true (List.all_eq_true.mp h a ha))

end EFLSixAnchors
