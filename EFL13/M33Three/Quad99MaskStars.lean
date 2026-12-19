module
public import EFL13.M33Three.TwoQuadTypes
public import EFL13.M33Three.PivotMap
@[expose] public section

namespace EFLTwoQuadTypes.MaskStars
open EFL13RankSixCatalogue

/-- A zero intersection mask separates the two actual point sets. -/
theorem disjoint_lines {a b : Nat} (h : a &&& b = 0) : Disjoint (line a) (line b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have ha := mem_line.mp hx
  have hb := mem_line.mp hy
  have hz := congrArg (fun m : Nat => m.testBit x.val) h
  simp [Nat.testBit_and, ha, hb] at hz

def outsidePair (p m : Nat) : Bool :=
  m.testBit p && ((List.finRange 13).countP (fun x => m.testBit x.val) == 3)

def ends (p : Nat) (r : List Nat) : List Nat :=
  (r.filter (outsidePair p)).map (fun m => m ^^^ 2^p)

/-- Increasing list indices are implicit in the head/tail comparison. -/
def apart : List Nat → Bool
  | [] => true
  | a :: xs => xs.all (fun b => a &&& b == 0) && apart xs

theorem decoded_apart {xs : List Nat} (h : apart xs = true) :
    xs.Pairwise (fun a b => Disjoint (line a) (line b)) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (fun b hb => disjoint_lines (beq_iff_eq.mp (List.all_eq_true.mp left b hb))) (ih right)

theorem all0 : roots0.all (fun r => apart (ends 8 r)) = true := by decide +kernel
theorem all1 : roots1.all (fun r => apart (ends 7 r)) = true := by decide +kernel

theorem all_disjoint_cases (r) (h : r ∈ roots0) :
    (ends 8 r).Pairwise (fun a b => Disjoint (line a) (line b)) :=
  decoded_apart (List.all_eq_true.mp all0 r h)
theorem all_intersecting_cases (r) (h : r ∈ roots1) :
    (ends 7 r).Pairwise (fun a b => Disjoint (line a) (line b)) :=
  decoded_apart (List.all_eq_true.mp all1 r h)
example : apart [3,5] = false := by decide +kernel
end EFLTwoQuadTypes.MaskStars
