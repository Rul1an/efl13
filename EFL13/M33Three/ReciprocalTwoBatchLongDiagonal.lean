module
public import EFL13.M33Three.ReciprocalTwoBatchLongJoint5
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Diagonal
open Bundles
set_option autoImplicit false
set_option maxHeartbeats 4800000

def read (x l n : Nat) := (List.range n).map fun i => x.testBit (l+i)

theorem bound (w : Nat) (hw : 0 < w) (xs : List Bool) :
    scatter w xs < 2^(w * xs.length) := by
  induction xs with
  | nil => simp [scatter]
  | cons b bs ih =>
    have lim := Nat.mul_le_mul_left (2^w) (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at lim
    have low : 1 < 2^w := Nat.one_lt_two_pow (by omega)
    rw [scatter,List.length_cons,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(w*bs.length))]
    split <;> omega

theorem single (x l n : Nat) :
    scatter 1 (read x l n) = (x >>> l) % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : i < n
  · have u := rectangle (l:=read x l n) (w:=1) (v:=1) (i:=0) (j:=i)
      (by decide) (by decide) (by simpa [read] using h)
    simpa [read,h] using u
  · have e := bound 1 (by decide) (read x l n)
    simp only [read,List.length_map,List.length_range,Nat.one_mul] at e
    unfold read
    rw [Nat.testBit_lt_two_pow (i:=i) (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [h]

def ones (w n : Nat) := scatter w (List.replicate n true)

theorem diagonal (x l n : Nat) (h : 0 < n) :
    scatter (n+1) (read x l n) =
      ((((x >>> l) % 2^n) * ones n n) &&& ones (n+1) n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < (n+1)*n
  · let j := i / (n+1)
    let k := i % (n+1)
    have hj : j < n := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)).mpr
      rwa [Nat.mul_comm]
    have hk : k < n+1 := Nat.mod_lt _ (by omega)
    have pos : i = (n+1)*j+k := (Nat.div_add_mod _ _).symm
    have hit := rectangle (l:=read x l n) (v:=1) (by have := Nat.one_lt_two_pow (show n+1 ≠ 0 by omega); exact this) hk
      (show j < (read x l n).length by simpa [read] using hj)
    have mask := rectangle (l:=List.replicate n true) (v:=1)
      (by exact Nat.one_lt_two_pow (by omega)) hk
      (show j < (List.replicate n true).length by simpa using hj)
    rw [Nat.one_mul] at hit mask
    unfold ones
    rw [pos,hit,mask]
    by_cases zero : k = 0
    · rw [zero,Nat.add_zero,Nat.add_mul,Nat.one_mul]
      have rect := rectangle (l:=List.replicate n true)
        (Nat.mod_lt (x >>> l) (Nat.two_pow_pos n)) hj
        (show j < (List.replicate n true).length by simpa using hj)
      rw [rect]
      simp [read,hj]
    · have off : Nat.testBit 1 k = false := Bool.eq_false_iff.mpr
        (fun a => zero (Nat.testBit_one_eq_true_iff_self_eq_zero.mp a))
      simp [off]
  · have a := bound (n+1) (by omega) (read x l n)
    have b := bound (n+1) (by omega) (List.replicate n true)
    simp only [read,List.length_map,List.length_range,List.length_replicate] at a b
    have le : 2^((n+1)*n) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    unfold ones read
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a le),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b le)]
    simp

theorem last (w : Nat) (xs : List Bool) (b : Bool) :
    scatter w (xs ++ [b]) = scatter w xs + 2^(w*xs.length) * (if b then 1 else 0) := by
  induction xs with
  | nil => simp [scatter]
  | cons u us ih =>
    rw [List.cons_append,scatter,ih,scatter,List.length_cons,Nat.mul_succ,Nat.pow_add,
      Nat.mul_add,Nat.add_assoc]
    simp only [Nat.mul_left_comm,Nat.mul_comm]

def fast (x l n a b c : Nat) :=
  ((((x >>> l) % 2^n) * a) &&& b) + if x.testBit (l+n) then c else 0

theorem expand (x l n : Nat) (h : 0 < n) :
    scatter (n+1) (read x l (n+1)) =
      fast x l n (ones n n) (ones (n+1) n) (2^((n+1)*n)) := by
  have eq : read x l (n+1) = read x l n ++ [x.testBit (l+n)] := by
    simp [read,List.range_succ]
  rw [eq,last,diagonal _ _ _ h]
  cases hlast : x.testBit (l+n) <;> simp [fast,read,hlast]

def plane (x m l n a b c : Nat) :=
  ((x % 2^l) % 2^m) + 2^m * (((x >>> l) % 2^(n+1)) * fast x l n a b c)

theorem plane_eq (x m l n : Nat) (h : 0 < n) {a b c : Nat}
    (ha : ones n n = a) (hb : ones (n+1) n = b) (hc : 2^((n+1)*n) = c) :
    plane x m l n a b c = tail m (n+1) (x % 2^l) (read x l (n+1)) := by
  rw [plane,tail,single,expand x l n h,ha,hb,hc,Nat.mod_mod]

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Diagonal
