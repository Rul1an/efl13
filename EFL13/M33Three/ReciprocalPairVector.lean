module
public import EFL13.M33Three.ReciprocalBroadcast
public import EFL13.M33Three.ReciprocalPairSignal
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open Batch
set_option maxHeartbeats 3200000

def cardOf (D : Stripe3.Board) (s : Rep) : Card10 :=
  (Stripe3.pack D s,possible D s)

/-- Matching input bits give matching counters, including when the positions differ. -/
theorem scanBits {f g : ℕ → ℕ} {a b : ℕ}
    (eq : ∀ t, (f t).testBit a = (g t).testBit b) (m : ℕ) :
    (tripleScan f m).1.testBit a = (tripleScan g m).1.testBit b ∧
    (tripleScan f m).2.1.testBit a = (tripleScan g m).2.1.testBit b ∧
    (tripleScan f m).2.2.testBit a = (tripleScan g m).2.2.testBit b := by
  induction m with
  | zero => simp [tripleScan]
  | succ m ih =>
    simp only [tripleScan,Nat.testBit_or,Nat.testBit_and,eq,ih.1,ih.2.1,ih.2.2,and_self]

/-- Word i of each card is the packed support of shade i.
    Use one spare bit in each lane. -/
def vectorGaps (D : Stripe3.Board) (r : Rep) (Z : List Card10) (n : ℕ) : ℕ → ℕ :=
  let w := D.w+1
  let live := tile w (Stripe3.full D) n
  let x := (cardOf D r).1
  fun t =>
    let used := tile w (x >>> (D.w*t)) n ||| pack w (fun z => z.1 >>> (D.w*t)) Z
    live ^^^ (live &&& used)

def vector (D : Stripe3.Board) (r : Rep) (Z : List Card10) (n : ℕ) : ℕ :=
  let w := D.w+1
  let both := tile w (cardOf D r).2 n &&& pack w Prod.snd Z
  both &&& (tripleScan (vectorGaps D r Z n) 9).2.2

theorem vectorOK {D : Stripe3.Board} {r s : Rep} {Z : List Card10} {n : ℕ}
    (size : Z.length ≤ 2^n) (hs : cardOf D s ∈ Z) :
    ∃ j < Z.length, ∀ i < D.w, (vector D r Z n).testBit ((D.w+1)*j+i) = true →
      (pairSignal D r s).testBit i = true := by
  obtain ⟨j,hj,pos⟩ := position hs (D.w+1)
  refine ⟨j,hj,?_⟩
  intro i hi hit
  have lt : i < D.w+1 := by omega
  have bound := hj.trans_le size
  have eq (t : ℕ) : (vectorGaps D r Z n t).testBit ((D.w+1)*j+i) =
      (gaps D (Stripe3.pack D r ||| Stripe3.pack D s) t).testBit i := by
    unfold vectorGaps gaps
    simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,tile_bit _ lt bound,
      pos _ _ lt,Nat.testBit_shiftRight,cardOf]
  have h := (scanBits eq 9).2.2
  unfold vector at hit
  simp only [Nat.testBit_and,tile_bit _ lt bound,pos _ _ lt,h,cardOf,Bool.and_eq_true] at hit
  unfold pairSignal
  split
  · rw [Nat.testBit_and,Bool.and_eq_true]
    exact hit.1
  simp only [Nat.testBit_and,Bool.and_eq_true]
  exact hit

end EFL13M33Three.QuadNine.Walk10.Few
