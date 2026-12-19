module
public import EFL13.M33Three.QuadNineSpace
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
set_option maxHeartbeats 2600000
def singlesOK (l : List Choice) :=
  l.all fun a => l.all fun b => a.1 == b.1 || decide (7 ≤ nbits (a.2 ||| b.2))
def key3 (a : Choice) := a.2 &&& 511
def stamp : List Choice → ℕ → Bool
  | [],_ => true
  | a :: xs,seen =>
    let n := nbits a.2
    if n = 3 then !seen.testBit (key3 a) && stamp xs (seen ||| (1 <<< key3 a))
    else decide (4 ≤ n) && stamp xs seen

variable {l : List Choice} {a d : Choice} {seen : ℕ}

theorem stamp_min (ok : stamp l seen = true) (h : a ∈ l) :
    3 ≤ nbits a.2 ∧ (nbits a.2 = 3 → seen.testBit (key3 a) = false) := by
  induction l generalizing seen with
  | nil => contradiction
  | cons c cs ih =>
    simp only [stamp] at ok
    split at ok
    · rw [Bool.and_eq_true,Bool.not_eq_true'] at ok
      rcases List.mem_cons.mp h with rfl|v
      · exact ⟨le_of_eq (by assumption : nbits a.2 = 3).symm,fun _ => ok.1⟩
      obtain ⟨lo,p⟩ := ih ok.2 v
      refine ⟨lo,fun k => ?_⟩
      have off := p k
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at off
      exact off.1
    · rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases List.mem_cons.mp h with rfl|v
      · exact ⟨by omega,by omega⟩
      exact ih ok.2 v

theorem stamp_pair (ok : stamp l seen = true) (ha : a ∈ l) (hd : d ∈ l)
    (ne : a.1 ≠ d.1) (low : nbits a.2 = 3) (other : nbits d.2 = 3) :
    key3 a ≠ key3 d := by
  induction l generalizing seen with
  | nil => contradiction
  | cons c cs ih =>
    simp only [stamp] at ok
    rcases List.mem_cons.mp ha with rfl|v
    · rw [ite_eq_left low,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hd with e|w
      · exact False.elim (ne (congrArg Prod.fst e.symm))
      have h := (stamp_min ok.2 w).2 other
      intro eq
      rw [Nat.testBit_or,eq,bit0 rfl] at h
      simp at h
    · rcases List.mem_cons.mp hd with rfl|w
      · rw [ite_eq_left other,Bool.and_eq_true] at ok
        have h := (stamp_min ok.2 v).2 low
        intro eq
        rw [Nat.testBit_or,← eq,bit0 rfl] at h
        simp at h
      · split at ok <;> rw [Bool.and_eq_true] at ok <;> exact ih ok.2 v w

theorem stamp_four (ok : stamp l seen = true) (ha : a ∈ l) (hd : d ∈ l) (ne : a.1 ≠ d.1) :
    4 ≤ (room a.2 ∪ room d.2).card :=
  room_four (stamp_min ok ha).1 (stamp_min ok hd).1 (stamp_pair ok ha hd ne)

theorem singles_seven (ok : singlesOK l = true) (ha : a ∈ l) (hd : d ∈ l) (ne : a.1 ≠ d.1) :
    7 ≤ (room a.2 ∪ room d.2).card := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp ok _ ha) _ hd
  rw [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  exact (v.resolve_left ne).trans (near_room _ _)
end EFL13M33Three.QuadNine
