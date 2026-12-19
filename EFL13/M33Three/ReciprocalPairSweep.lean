module
public import EFL13.M33Three.ReciprocalBroadcast
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Few
open Batch
set_option maxHeartbeats 3200000

def twoFlags (h : ℕ) (Z : List Card10) (p : ℕ) :=
  let m := pack (h+1) (fun _ => 2^h-1) Z
  let x := p &&& m
  (x &&& (x + m)) + m

private def tick (h : ℕ) (Z : List Card10) (p : ℕ) :=
  let m := pack (h+1) (fun _ => 2^h-1) Z
  (p &&& m) + m

private theorem parts (h : ℕ) (a : Card10) (Z : List Card10) (p : ℕ) :
    tick h (a::Z) p / 2^(h+1) = tick h Z (p / 2^(h+1)) ∧
    tick h (a::Z) p % 2^(h+1) = p % 2^h + (2^h-1) := by
  let f : Card10 → ℕ := fun _ => 2^h-1
  have pos := Nat.two_pow_pos h
  have eq := pow_succ (2 : ℕ) h
  have lt : 2^h-1 < 2^(h+1) := by omega
  have v := modPack (h+1) a Z f lt
  have u : (p &&& pack (h+1) f (a::Z)) % 2^(h+1) = p % 2^h := by
    rw [Nat.and_mod_two_pow,v]
    change p % 2^(h+1) &&& (2^h-1) = p % 2^h
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]
  have sm : p % 2^h + f a < 2^(h+1) := by
    have := Nat.mod_lt p pos
    dsimp [f]
    omega
  change ((p &&& pack (h+1) f (a::Z)) + pack (h+1) f (a::Z)) / 2^(h+1) =
    (p / 2^(h+1) &&& pack (h+1) f Z) + pack (h+1) f Z ∧
    ((p &&& pack (h+1) f (a::Z)) + pack (h+1) f (a::Z)) % 2^(h+1) =
      p % 2^h + f a
  constructor
  · rw [Nat.add_div (Nat.two_pow_pos _),u,v,ite_eq_right (not_le.mpr sm),
      Nat.add_zero,Nat.and_div_two_pow,divPack]
  · rw [Nat.add_mod,u,v,Nat.mod_eq_of_lt sm]

private theorem lane {h : ℕ} {Z : List Card10} {j : ℕ} (hj : j < Z.length) (p : ℕ) :
    ∃ v : ℕ, (∀ i, v.testBit i = (decide (i < h) && p.testBit ((h+1)*j+i))) ∧
      ∀ i ≤ h, (tick h Z p).testBit ((h+1)*j+i) = (v + (2^h-1)).testBit i := by
  induction Z generalizing j p with
  | nil => simp at hj
  | cons a xs ih =>
    cases j with
    | zero =>
      refine ⟨p % 2^h,fun i => ?_,fun i hi => ?_⟩
      · simp [Nat.testBit_mod_two_pow]
      have eq := congrArg (fun x : ℕ => x.testBit i) (parts h a xs p).2
      simpa [Nat.testBit_mod_two_pow,show i < h+1 by omega] using eq
    | succ j =>
      obtain ⟨v,u,t⟩ := ih (j:=j) (by simpa using hj) (p / 2^(h+1))
      refine ⟨v,fun i => ?_,fun i hi => ?_⟩
      · rw [u,Nat.testBit_div_two_pow,Nat.mul_add,Nat.mul_one,Nat.add_right_comm]
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm ((h+1)*j),Nat.add_assoc,Nat.add_comm (h+1),
        Nat.testBit_add,(parts h a xs p).1,t i hi]

private theorem one {h : ℕ} {Z : List Card10} {p j : ℕ} (hj : j < Z.length)
    (ok : (tick h Z p).testBit ((h+1)*j+h) = true) :
    ∃ i < h, p.testBit ((h+1)*j+i) = true := by
  obtain ⟨v,b,t⟩ := lane (h:=h) hj p
  by_contra! empty
  have zero : v = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < h
    · simp [b i, hi, empty i hi]
    simp [b i,hi]
  have lt : 2^h-1 < 2^h := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  rw [t h le_rfl,zero,Nat.zero_add,Nat.testBit_lt_two_pow lt] at ok
  contradiction

theorem twoFlags_sound {h : ℕ} {Z : List Card10} {p j : ℕ} (hj : j < Z.length)
    (ok : (twoFlags h Z p).testBit ((h+1)*j+h) = true) :
    ∃ i < h, ∃ l < h, i ≠ l ∧ p.testBit ((h+1)*j+i) = true ∧
      p.testBit ((h+1)*j+l) = true := by
  have eq : twoFlags h Z p = tick h Z (p &&& tick h Z p) := by
    simp only [twoFlags,tick,Nat.and_assoc]
    rw [Nat.and_comm (pack _ _ _)]
  rw [eq] at ok
  obtain ⟨i,hi,hit⟩ := one hj ok
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  refine ⟨i,hi,?_⟩
  obtain ⟨v,b,t⟩ := lane (h:=h) hj p
  by_contra! n
  have single : v = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro l
    by_cases eqi : i = l
    · subst l
      simp [b i,hi,hit.1]
    by_cases hl : l < h
    · simp [b l,hl,eqi,n l hl eqi hit.1]
    simp [b l,hl,eqi]
  have lt : 2^i-1 < 2^i := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have bd := lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le)
  have mod : (v + (2^h-1)) % 2^h = 2^i-1 := by
    have := Nat.two_pow_pos h
    rw [single,show 2^i+(2^h-1) = 2^i-1 + 2^h by have := Nat.two_pow_pos i; omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt bd]
  have contradictionBit := congrArg (fun x : ℕ => x.testBit i) mod
  have vbit := hit.2
  rw [t i hi.le] at vbit
  simp [Nat.testBit_mod_two_pow,hi,Nat.testBit_lt_two_pow lt,vbit] at contradictionBit

end EFL13M33Three.QuadNine.Walk10.Few
