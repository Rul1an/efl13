module
public import EFL13.M33Three.ReciprocalTwoBatchThreeCover
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
set_option maxHeartbeats 3200000

/-- Only the four flags depend on the selector. The sixteen results are expressions
in the fixed planes alone, shared across rows with the same local selection. -/
def pickFour (a b c d : ℕ) : Bool → Bool → Bool → Bool → ℕ
  | false, false, false, false => 0
  | false, false, false, true  => d
  | false, false, true,  false => c
  | false, false, true,  true  => c ||| d
  | false, true,  false, false => b
  | false, true,  false, true  => b ||| d
  | false, true,  true,  false => b ||| c
  | false, true,  true,  true  => b ||| (c ||| d)
  | true,  false, false, false => a
  | true,  false, false, true  => a ||| d
  | true,  false, true,  false => a ||| c
  | true,  false, true,  true  => a ||| (c ||| d)
  | true,  true,  false, false => a ||| b
  | true,  true,  false, true  => a ||| (b ||| d)
  | true,  true,  true,  false => a ||| (b ||| c)
  | true,  true,  true,  true  => a ||| (b ||| (c ||| d))

theorem pickFour_eq (a b c d : ℕ) (u v w x : Bool) :
    pickFour a b c d u v w x =
      (if u then a else 0) ||| ((if v then b else 0) |||
        ((if w then c else 0) ||| (if x then d else 0))) := by
  cases u <;> cases v <;> cases w <;> cases x <;> simp [pickFour]

/-- Combine arbitrary indexed planes in groups of four. The tail has at most three entries. -/
def combine4 (bits : ℕ) : List (ℕ × ℕ) → ℕ
  | a :: b :: c :: d :: rest =>
    pickFour a.2 b.2 c.2 d.2 (bits.testBit a.1) (bits.testBit b.1)
      (bits.testBit c.1) (bits.testBit d.1) ||| combine4 bits rest
  | rest => combine333 bits rest

theorem combine4_eq (bits : ℕ) (planes : List (ℕ × ℕ)) :
    combine4 bits planes = combine333 bits planes := by
  fun_induction combine4 bits planes
  · rw [pickFour_eq]
    simp_all only [combine333,Nat.or_assoc]
  · rfl

theorem hit4 {bits j : ℕ} {planes : List (ℕ × ℕ)}
    (h : (combine4 bits planes).testBit j = true) :
    ∃ k v, (k,v) ∈ planes ∧ bits.testBit k = true ∧ v.testBit j = true := by
  rw [combine4_eq] at h
  exact hit333 h

end EFL13M33Three.QuadNine.Walk10.Few
