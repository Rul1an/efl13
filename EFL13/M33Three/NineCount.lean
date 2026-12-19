module
public import EFL13.M33Three.NineJoin
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
def stripe : Nat → Nat
  | 0 => 0
  | n+1 => stripe n ||| 2^(8*n)

def support (w n : Nat) := (range n).filter (fun i => w.testBit (8*i) = true)

theorem stripe_lt (n : Nat) : stripe n < 2^(8*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [stripe,Nat.or_two_pow_eq_add_of_lt ih,Nat.mul_succ,pow_add]
    rw [show (2:Nat)^8=256 by decide]
    have := Nat.two_pow_pos (8*n)
    omega

theorem single (w n : Nat) :
    w &&& 2^n = if w.testBit n then 2^n else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases eq : n = i
  · subst i
    cases h : w.testBit n <;> simp [h,Nat.testBit_and]
  cases h : w.testBit n <;> simp [Nat.testBit_and,Nat.testBit_two_pow_of_ne eq]

theorem pop (w n : Nat) (bound : n < 255) :
    (w &&& stripe n) % 255 = (support w n).card := by
  induction n with
  | zero => simp [stripe,support]
  | succ n ih =>
    have prev := ih (by omega)
    rw [stripe,Nat.and_or_distrib_left,single]
    have eq : support w (n+1) = if w.testBit (8*n) then insert n (support w n) else support w n := by
      unfold support
      rw [range_add_one,filter_insert]
    rw [eq]
    by_cases h : w.testBit (8*n) = true
    · simp only [h,ite_true]
      have lt : w &&& stripe n < 2^(8*n) := Nat.and_le_right.trans_lt (stripe_lt n)
      have modpow : 2^(8*n) % 255 = 1 := by
        rw [pow_mul,Nat.pow_mod]
        rw [show (2:Nat)^8%255=1 by decide,one_pow]; decide
      rw [Nat.or_two_pow_eq_add_of_lt lt,Nat.add_mod,prev,modpow,card_insert_of_notMem (by simp [support])]
      have le : (support w n).card ≤ n := (card_filter_le _ _).trans_eq (card_range _)
      exact Nat.mod_eq_of_lt (by omega)
    simpa [h] using prev

def spread (d : Nat) := d ||| (d >>> 1) ||| (d >>> 2) ||| (d >>> 3)
def diff (a b : Nat) := spread (a ^^^ b)
def atRow (a i : Nat) := (a >>> (8*i)) &&& 15
def good (a b c : Nat) := diff a b &&& diff b c &&& diff a c

theorem diff_ne (a b i : Nat) (yes : (diff a b).testBit (8*i) = true) :
    atRow a i ≠ atRow b i := by
  intro eq
  have same (j : Nat) (lt : j < 4) : (a ^^^ b).testBit (8*i+j) = false := by
    have e := congrArg (fun w : Nat => w.testBit j) eq
    have on : Nat.testBit 15 j = true := by
      rw [show (15:Nat)=2^4-1 by decide,Nat.testBit_two_pow_sub_one];exact decide_eq_true lt
    simp only [atRow,Nat.testBit_and,Nat.testBit_shiftRight,on,Bool.and_true] at e
    simp [Nat.testBit_xor,e]
  simp only [diff,spread,Nat.testBit_or,Nat.testBit_shiftRight] at yes
  rw [show 1+8*i=8*i+1 by omega,show 2+8*i=8*i+2 by omega,show 3+8*i=8*i+3 by omega,
    same 1 (by decide),same 2 (by decide),same 3 (by decide)] at yes
  have z := same 0 (by decide)
  rw [Nat.add_zero] at z
  rw [z] at yes
  contradiction
end EFL13M33Three.NineSplit
