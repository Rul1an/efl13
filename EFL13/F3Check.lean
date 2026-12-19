module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section

/-! The standard configuration of three fives in triangle position and `q` quads through
the outer point 12, the removal rank of the lines, and the finite local degree check. -/
namespace EFLF3
open Finset

/-- Masks of `{0,1,3,4,5}`, `{0,2,6,7,8}`, `{1,2,9,10,11}` and the quads
`{3,6,9,12}`, `{4,7,10,12}`, `{5,8,11,12}`. -/
def longMask : ℕ → ℕ
  | 0 => 59
  | 1 => 453
  | 2 => 3590
  | 3 => 4680
  | 4 => 5264
  | _ => 6432

def longLine (j : ℕ) : Finset (Fin 13) := univ.filter (fun x => (longMask j).testBit x.val)

/-- The three fives and the first `q` quads. -/
def std (q : ℕ) : Finset (Finset (Fin 13)) := (range (3 + q)).image longLine

/-- Point type: corner 1, private point on a quad 3, free private point 9, outer point 27. -/
def code (q : ℕ) (x : Fin 13) : ℕ :=
  if x.val < 3 then 1 else if x.val = 12 then 27 else if (x.val - 3) % 3 < q then 3 else 9

/-- Removal phase of a two-point line from the sum of its point codes. -/
def phaseOf (s : ℕ) : ℕ :=
  if s = 4 then 1 else if s = 10 then 2 else if s = 6 then 3 else if s = 12 then 4
  else if s = 18 then 5 else if s = 28 then 6 else if s = 36 then 7 else 0

/-- Lines with at least three points come last. -/
def rank (q : ℕ) (L : Finset (Fin 13)) : ℕ :=
  if 3 ≤ L.card then 8 else phaseOf (∑ x ∈ L, code q x)

def psi (q : ℕ) (x u : Fin 13) : ℕ := phaseOf (code q x + code q u)

/-- No standard long line contains both points. -/
def apart (q : ℕ) (a b : Fin 13) : Prop :=
  ∀ j, j < 3 + q → ¬((longMask j).testBit a.val = true ∧ (longMask j).testBit b.val = true)

instance (q : ℕ) (a b : Fin 13) : Decidable (apart q a b) := by unfold apart; infer_instance

/-- Number of standard long lines through `x`. -/
def lc (q : ℕ) (x : Fin 13) : ℕ := ((range (3 + q)).filter (fun j => (longMask j).testBit x.val)).card

/-- Points that a two-point line through `x`, removed no earlier than `{x,u}`, may use. -/
def pairPts (q : ℕ) (x u : Fin 13) : Finset (Fin 13) :=
  univ.filter (fun y => y ≠ x ∧ y ≠ u ∧ apart q x y ∧ psi q x u ≤ psi q x y)

/-- Points that a short line through `x` other than `{x,u}` may use. -/
def shortPts (q : ℕ) (x u : Fin 13) : Finset (Fin 13) :=
  univ.filter (fun y => y ≠ x ∧ y ≠ u ∧ apart q x y ∧
    (psi q x u ≤ psi q x y ∨ ∃ w : Fin 13, w ≠ x ∧ w ≠ u ∧ w ≠ y ∧ apart q x w ∧ apart q y w))

/-- Upper bound for the lines through `x` that are still present when `{x,u}` is removed. -/
def budget (q : ℕ) (x u : Fin 13) : ℕ := lc q x + ((shortPts q x u).card + (pairPts q x u).card) / 2

/-- The local degree check for every possible two-point line. -/
theorem check (q : ℕ) (hq : q = 1 ∨ q = 2 ∨ q = 3) :
    ∀ x u : Fin 13, x ≠ u → apart q x u → budget q x u + budget q u x ≤ 12 := by
  rcases hq with rfl | rfl | rfl <;> decide +kernel

theorem longLine_card (j : ℕ) (hj : j < 6) : 4 ≤ (longLine j).card ∧ (longLine j).card ≤ 5 := by
  have all : ∀ i, i < 6 → 4 ≤ (longLine i).card ∧ (longLine i).card ≤ 5 := by decide
  exact all j hj

theorem phaseOf_le (s : ℕ) : phaseOf s ≤ 7 := by
  unfold phaseOf
  split_ifs <;> omega

end EFLF3

