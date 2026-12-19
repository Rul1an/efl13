module
public import EFL13.R6.ReserveOne
@[expose] public section

namespace EFL13Geometry
open Finset LL EFL13C9Census EFL13K0Census

structure SmallReserve (Q : Family) (L : Line) (Z : Family) (Y : Line) (pm : P → P) : Prop where
  outside : Z ⊆ Out Q L
  matching : ∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → Disjoint A B
  piCovered : ∀ x ∈ Pi Q L, ∃ M ∈ Z, x ∈ M
  yHp : Y ∈ Hp Q L
  yL : Y ≠ L
  yNot : Y ∉ Z
  full : ∀ x ∉ L, (thru (Anc Q L) x).card + o Q L x = 6 → (∃ M ∈ Z, x ∈ M) ∨ x ∈ Y
  points : ∀ a ∈ Unused Q L, pm a ∉ L ∧ pm a ∉ Y
  distinct : ∀ a ∈ Unused Q L, ∀ b ∈ Unused Q L, pm a = pm b → a = b
  small : (ph1 Q L (insert Y (insert L Z))).card ≤ 11

def hasSmallC1Reserve (Q : Family) : Prop :=
  ∃ L ∈ Q, L.card = 6 ∧ C1 Q L ∧ ∃ Z Y pm, SmallReserve Q L Z Y pm

theorem color_of_small_c1 {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (h : hasSmallC1Reserve Q) : EFL13Completion.Colorable Q := by
  obtain ⟨L,hl,six,c1,Z,Y,pm,w⟩ := h
  exact EFL13OneColour.color_with_reserve ⟨size,linear,cover⟩ hl six c1.1 Z w.outside w.matching
    w.piCovered Y w.yHp w.yL w.yNot w.full pm w.points w.distinct w.small

end EFL13Geometry
