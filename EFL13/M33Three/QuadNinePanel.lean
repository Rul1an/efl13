module
public import EFL13.M33Three.QuadNineSpace
public import EFL13.M33Three.QuadNineColsK2
@[expose] public section
namespace EFL13M33Three.QuadNine.Panel
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 5600000
set_option exponentiation.threshold 1024
abbrev Paint := ℕ × Job
def six : ℕ := 0xfffefee8fee8e880fee8e880e8808000fee8e880e8808000e880800080000000fee8e880e8808000e880800080000000e8808000800000008000000000000000
theorem pass : ∀ i : Fin 512, six.testBit i.val = true → 6 ≤ nbits i.val := by decide +kernel
def cut (m : ℕ) := m &&& ((1 <<< 378) - 1)
def line (i m : ℕ) := cut m <<< (378*i)
def partners (x : ℕ) : List Choice → ℕ
  | [] => 0
  | y :: ys => (if six.testBit (x ||| y.2) then 1 <<< y.1 else 0) ||| partners x ys

def panel (v : List Choice) : List Choice → ℕ
  | [] => 0
  | x :: xs => line x.1 (partners x.2 v) ||| panel v xs
def live (a : Paint) := active 2 (jobMask a.2) a.2.1 a.1 (jobShade a.2).val
def test (t : PairState) (a : Paint) :=
  jobGood t colsK2 a.2 && backOK a.2.1 a.1 && (live a).all fun x => decide (4 ≤ nbits x.2)
def paint (a : Paint) := panel (live a) (live a)
def total : List Paint → ℕ
  | [] => 0
  | a :: as => paint a ||| total as

variable {i j m n : ℕ}
theorem hitLine (hj : j < 378) (h : (line n m).testBit (378*i+j) = true) :
    n = i ∧ m.testBit j = true := by
  rw [line,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  have b := h.2
  rw [cut,Nat.testBit_and,Bool.and_eq_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at b
  have e : n = i := by omega
  exact ⟨e,by simpa [e] using b.1⟩

theorem hitPart {x : ℕ} {v : List Choice} (h : (partners x v).testBit j = true) :
    ∃ b, (j,b) ∈ v ∧ 6 ≤ nbits (x ||| b) := by
  induction v with
  | nil => simp [partners] at h
  | cons y ys ih =>
    rw [partners,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with l|r
    · split at l
      · rename_i ok
        have e : j = y.1 := by symm;simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using l
        have size : x ||| y.2 < 512 := by
          by_contra! big
          have low : six < 2 ^ (x ||| y.2) := lt_of_lt_of_le (by decide +kernel : six < 2^512)
            (Nat.pow_le_pow_right (by decide) big)
          rw [Nat.testBit_lt_two_pow low] at ok
          contradiction
        exact ⟨y.2,by rw [e];exact List.mem_cons_self,pass ⟨_,size⟩ ok⟩
      · simp at l
    obtain ⟨b,k,e⟩ := ih r
    exact ⟨b,List.mem_cons_of_mem _ k,e⟩

theorem hitPanel {v w : List Choice} (hj : j < 378)
    (h : (panel v w).testBit (378*i+j) = true) :
    ∃ a b, (i,a) ∈ w ∧ (j,b) ∈ v ∧ 6 ≤ nbits (a ||| b) := by
  induction w with
  | nil => simp [panel] at h
  | cons x xs ih =>
    rw [panel,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with l|r
    · obtain ⟨e,u⟩ := hitLine hj l
      obtain ⟨b,hb,k⟩ := hitPart u
      exact ⟨x.2,b,by rw [← e];exact List.mem_cons_self,hb,k⟩
    obtain ⟨a,b,t,y,z⟩ := ih r
    exact ⟨a,b,List.mem_cons_of_mem _ t,y,z⟩
end EFL13M33Three.QuadNine.Panel
