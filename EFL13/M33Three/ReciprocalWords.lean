module
public import EFL13.M33Three.ReciprocalEntry
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Batch
set_option maxHeartbeats 3200000
/- The mask is `x % 2^w`, written without a division: some checkers divide long numbers slowly. -/
def combine (w x y : ℕ) := (x &&& ((1 <<< w) - 1)) ||| (y <<< w)
theorem low (x y : ℕ) {w i : ℕ} (h : i < w) :
    (combine w x y).testBit i = x.testBit i := by
  unfold combine
  rw [Nat.shiftLeft_eq (1 : ℕ),Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,h,not_le.mpr h]
theorem high (x y : ℕ) {w i : ℕ} :
    (combine w x y).testBit (w+i) = y.testBit i := by
  unfold combine
  rw [Nat.shiftLeft_eq (1 : ℕ),Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]

def tile (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => let v := tile w x n; combine (w * 2^n) v v
theorem tile_bit (x : ℕ) {w i j n : ℕ} (hi : i < w) (hj : j < 2^n) :
    (tile w x n).testBit (w*j+i) = x.testBit i := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero] at hj
    rw [show j = 0 by omega]
    simp [tile]
  | succ n ih =>
    rw [pow_succ] at hj
    by_cases h : j < 2^n
    · have le := Nat.mul_le_mul_left w (show j+1 ≤ 2^n from h)
      rw [Nat.mul_add,Nat.mul_one] at le
      simp only [tile,low _ _ (show w*j+i < w*2^n by omega)]
      exact ih h
    · have eq : w*j+i = w*2^n + (w*(j-2^n)+i) := by
        rw [← Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le (by omega)]
      simp only [tile,eq,high]
      exact ih (by omega)

def pack (w : ℕ) (f : Card10 → ℕ) : List Card10 → ℕ
  | [] => 0
  | a::xs => combine w (f a) (pack w f xs)
theorem position {Z : List Card10} {c : Card10} (h : c ∈ Z) (w : ℕ) :
    ∃ j < Z.length, ∀ (f : Card10 → ℕ) (i : ℕ), i < w →
      (pack w f Z).testBit (w*j+i) = (f c).testBit i := by
  induction Z with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · refine ⟨0,by simp,fun f i hi => ?_⟩
      simp only [Nat.mul_zero,Nat.zero_add,pack,low _ _ hi]
    obtain ⟨j,hj,b⟩ := ih m
    refine ⟨j+1,by simpa,fun f i hi => ?_⟩
    rw [pack,Nat.mul_add,Nat.mul_one,Nat.add_comm (w*j),Nat.add_assoc,high,b _ _ hi]

def collapse : ℕ → ℕ → ℕ
  | 0,x => x
  | d+1,x => let y := collapse d x; y ||| (y >>> 2^d)
theorem extract {d x s : ℕ} (h : (collapse d x).testBit s = true) :
    ∃ i < 2^d, x.testBit (s+i) = true := by
  induction d generalizing s with
  | zero => exact ⟨0,by decide,by simpa [collapse] using h⟩
  | succ d ih =>
    simp only [collapse,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rw [pow_succ]
    rcases h with p|p
    · obtain ⟨i,hi,k⟩ := ih p
      exact ⟨i,by omega,k⟩
    obtain ⟨i,hi,k⟩ := ih p
    exact ⟨2^d+i,by omega,by rw [← Nat.add_assoc,Nat.add_comm s];exact k⟩
end EFL13M33Three.QuadNine.Walk10.Batch
