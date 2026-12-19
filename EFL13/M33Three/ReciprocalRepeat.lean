module
public import EFL13.M33Three.ReciprocalSwitch
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch
set_option maxHeartbeats 3200000
def repeatBits (h x : ℕ) (Z : List Card10) :=
  x % 2^h * pack (h+1) (fun _ => 1) Z

theorem repeatStep (h x : ℕ) (c : Card10) (Z : List Card10) :
    repeatBits h x (c::Z) = x % 2^h + 2^(h+1) * repeatBits h x Z := by
  let f : Card10 → ℕ := fun _ => 1
  have b : f c < 2^(h+1) := by
    change 1 < 2^(h+1)
    rw [pow_succ]
    have := Nat.two_pow_pos h
    omega
  have e := Nat.mod_add_div (pack (h+1) f (c::Z)) (2^(h+1))
  rw [divPack,modPack (h+1) c Z f b] at e
  change x % 2^h * pack (h+1) f (c::Z) = _
  rw [← e,Nat.mul_add,Nat.mul_left_comm _ (2^(h+1))]
  simp [repeatBits,f]

theorem repeatBit (x : ℕ) {h j i : ℕ} (hi : i < h) {Z : List Card10} (hj : j < Z.length) :
    (repeatBits h x Z).testBit ((h+1)*j+i) = x.testBit i := by
  have bound : x % 2^h < 2^(h+1) := by
    have := Nat.mod_lt x (Nat.two_pow_pos h)
    rw [pow_succ]
    omega
  induction Z generalizing j with
  | nil => simp at hj
  | cons c Z ih =>
    rw [repeatStep]
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add]
      have e := congrArg (fun y : ℕ => y.testBit i)
        (Nat.add_mul_mod_self_left (x % 2^h) (2^(h+1)) (repeatBits h x Z))
      rw [Nat.mod_eq_of_lt bound] at e
      simp only [Nat.testBit_mod_two_pow,hi,show i < h+1 by omega,decide_true,Bool.true_and] at e
      exact e
    | succ j =>
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm ((h+1)*j),Nat.add_assoc,Nat.add_comm (h+1),
        Nat.testBit_add,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt bound,Nat.zero_add]
      exact ih (by simpa using hj)
end EFL13M33Three.QuadNine.Walk10.Batch
