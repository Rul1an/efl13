module
public import EFL13.MaskBridge
@[expose] public section

namespace EFLMask

theorem mask_lt {n : ℕ} (a : Finset (Fin n)) : mask a < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h : (mask a).testBit i with
  | false => rfl
  | true =>
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ((testBit_mask _ _).mp h)
    exact False.elim (Nat.not_lt_of_ge hi x.isLt)

def decode (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => m.testBit i.val

@[simp] theorem decode_mask {n : ℕ} (a : Finset (Fin n)) : decode n (mask a) = a := by
  ext i
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, testBit_mask, Finset.mem_map]
  constructor
  · rintro ⟨j,hj,h⟩
    exact Fin.ext h ▸ hj
  · intro hi
    exact ⟨i,hi,rfl⟩

theorem mask_decode {n m : ℕ} (bound : m < 2^n) : mask (decode n m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have eq : ((mask (decode n m)).testBit i = true) ↔ m.testBit i = true := by
      rw [testBit_mask, Finset.mem_map]
      constructor
      · rintro ⟨v,hv,rfl⟩
        simpa [decode] using hv
      · intro bit
        exact ⟨⟨i,hi⟩, by simpa [decode] using bit, rfl⟩
    exact Bool.eq_iff_iff.mpr eq
  · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (mask_lt _) le),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le bound le)]

/-- Every legal line mask has exactly one inverse as a set of points. -/
def maskEquiv (n : ℕ) : Finset (Fin n) ≃ Fin (2^n) where
  toFun a := ⟨mask a, mask_lt a⟩
  invFun m := decode n m.val
  left_inv := decode_mask
  right_inv m := Fin.ext (mask_decode m.isLt)

end EFLMask


