module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairClosure
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairClosure
open Finset LL NineRows Bundles
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
set_option autoImplicit false
set_option maxRecDepth 8192

variable {T : Family} {wide : Layer} {xs : List ℕ}
variable {n x y i j k d : ℕ}

def grid (n z i : ℕ) := z >>> (n*i)

def place (n x k : ℕ) :=
  if x.testBit k then (x % 2^n) <<< (n*k) else 0

def sparse (n x : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,y =>
    if y == 0 then 0 else
    let k := y.log2
    place n x k ||| sparse n x d (y ^^^ (1 <<< k))

def matrix (n : ℕ) (xs : List ℕ) := unionBits (fun x => sparse n x 4 x) xs

theorem place_ok (hj : j < n) (h : (place n x k).testBit (n*i+j) = true) :
    x.testBit i = true ∧ x.testBit j = true := by
  unfold place at h
  split at h
  next b =>
    rw [Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    have e : k = i := by
      rcases lt_trichotomy k i with lt|eq|gt
      · have ge := Nat.mul_le_mul_left n (Nat.succ_le_of_lt lt)
        rw [Nat.mul_succ] at ge
        omega
      · exact eq
      · have ge := Nat.mul_le_mul_left n (Nat.succ_le_of_lt gt)
        rw [Nat.mul_succ] at ge
        omega
    subst k
    exact ⟨b,by simpa only [Nat.add_sub_cancel_left] using h.2.2⟩
  next => simp at h

theorem sparse_ok (hj : j < n) (h : (sparse n x d y).testBit (n*i+j) = true) :
    x.testBit i = true ∧ x.testBit j = true := by
  induction d generalizing y with
  | zero => simp [sparse] at h
  | succ d ih =>
    rw [sparse] at h
    split at h
    · simp at h
    · rw [Nat.testBit_or,Bool.or_eq_true] at h
      exact h.elim (place_ok hj) (fun u => ih u)

theorem packed (squares : ∀ x ∈ xs, ∀ i j : ℕ, ∀ hi : i < wide.length, ∀ hj : j < wide.length,
    x.testBit i = true → x.testBit j = true → PairWins T (base wide[i]) (base wide[j]))
    (eq : matrix wide.length xs = y) : Good T wide (grid wide.length y) := by
  intro i j hi hj bit
  rw [grid,← eq,Nat.testBit_shiftRight] at bit
  obtain ⟨x,hx,b⟩ := useBit (f := fun z => sparse wide.length z 4 z) (l := xs) bit
  have hh := sparse_ok (i := i) hj b
  exact squares x hx i j hi hj hh.1 hh.2

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairClosure
