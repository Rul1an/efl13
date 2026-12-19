module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPending
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables
open OddThree.OrbitRows Bundles
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {r : Rep} (K : Slim.Kit r) (data : ℕ → List ℕ)

/-- A block need only cover the second-row mask z. Each tail is still checked in full. -/
def part (b c d : ℕ) (t : Rep) (gs : List (List ℕ)) (z : ℕ) : Bool :=
  (gs.all fun g => g.all (K.flag t) &&
    unionBits (fun k => cached K data d k *
      Memo.stride (rows r d).length (rows r c).length (cached K data c k)) g ==
      2^((rows r d).length * (rows r c).length)-1) &&
    unionBits (common (cached K data b) (rows r b).length) gs == z

private theorem orAppend {α : Type} (f : α → ℕ) (x y : List α) :
    unionBits f (x ++ y) = unionBits f x ||| unionBits f y := by
  induction x with
  | nil => simp [unionBits]
  | cons a t ih => rw [List.cons_append,unionBits,ih,unionBits,Nat.or_assoc]

variable {K data}
theorem joinPart {b c d : ℕ} {t : Rep} {x y : List (List ℕ)} {z w : ℕ}
    (l : part K data b c d t x z = true) (h : part K data b c d t y w = true) :
    part K data b c d t (x ++ y) (z ||| w) = true := by
  simp only [part,Bool.and_eq_true,beq_iff_eq] at l h ⊢
  constructor
  · simp only [List.all_append,l.1,h.1,Bool.true_and]
  · rw [orAppend,l.2,h.2]

theorem singlePart {a b c d : ℕ} {t : Rep} {pack : Slim.Kit.Bundle}
    (h : part K data b c d t (K.lookup pack a b t) (2^(rows r b).length-1) = true) :
    [t].all (rowCheck K data pack a b c d) = true := by
  have yes : rowCheck K data pack a b c d t = true := h
  simp [yes]

theorem finishPart {a b c d : ℕ} {t : Rep} {pack : Slim.Kit.Bundle}
    {gs : List (List ℕ)} {z : ℕ} (h : part K data b c d t gs z = true)
    (whereAt : K.lookup pack a b t = gs) (full : 2^(rows r b).length-1 = z) :
    [t].all (rowCheck K data pack a b c d) = true := by
  apply singlePart
  rw [whereAt,full]
  exact h

end EFL13M33Three.QuadNine.OddFour.Tables
