module
public import EFL13.M33Three.LeafCrossPacked
@[expose] public section

namespace EFL13M33Three.Cross

def turn (n w : Nat) : Nat := 2^n * (w % 2^n) + w / 2^n

def matrix (n : Nat) (rows : List (List Nat)) :=
  crossCheck (2*n) rows.flatten (rows.map (List.map (turn n)))

def Joint (n x y : Nat) : Prop :=
  ∃ i < n, (x.testBit i = true ∧ y.testBit (i+n) = true) ∨
    (x.testBit (i+n) = true ∧ y.testBit i = true)

theorem switch {n x y : Nat} (hx : x < 2^(2*n)) (hy : y < 2^(2*n))
    (nz : x &&& turn n y ≠ 0) : Joint n x y := by
  have found : ∃ j, (x &&& turn n y).testBit j = true := by
    apply Classical.byContradiction
    intro h
    apply nz
    apply Nat.eq_of_testBit_eq
    intro i
    have ne : (x &&& turn n y).testBit i ≠ true := fun e => h ⟨i,e⟩
    simp [ne]
  obtain ⟨j,h⟩ := found
  rw [Nat.testBit_and] at h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have small : j < 2*n := by
    apply Classical.byContradiction
    intro bad
    have lt := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*n ≤ j by omega))
    rw [Nat.testBit_lt_two_pow lt] at a
    contradiction
  have q : y / 2^n < 2^n := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add,← Nat.two_mul]
    exact hy
  rw [turn,Nat.testBit_two_pow_mul_add _ q] at b
  by_cases k : j < n
  · rw [ite_eq_left k,Nat.testBit_div_two_pow] at b
    exact ⟨j,k,.inl ⟨a,b⟩⟩
  have r : j-n < n := by omega
  rw [ite_eq_right k,Nat.testBit_mod_two_pow,decide_eq_true r,Bool.true_and] at b
  exact ⟨j-n,r,.inr ⟨by rw [show j-n+n=j by omega];exact a,b⟩⟩

theorem matrixSound {n : Nat} {rows : List (List Nat)} (ok : matrix n rows)
    {x y : Nat} (m : x ∈ rows.flatten) (j : y ∈ rows.flatten) : Joint n x y := by
  have sub : turn n y ∈ (rows.map (List.map (turn n))).flatten := by
    obtain ⟨r,h,e⟩ := List.mem_flatten.mp j
    exact List.mem_flatten.mpr ⟨r.map (turn n),List.mem_map.mpr ⟨r,h,rfl⟩,List.mem_map.mpr ⟨y,e,rfl⟩⟩
  have sm (i) (p : i ∈ rows.flatten) : i < 2^(2*n) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (show crossCheck (2*n) rows.flatten (rows.map (List.map (turn n))) from ok)).2 i p)).1
  exact switch (sm _ m) (sm _ j) (crossSound ok m sub)

end EFL13M33Three.Cross
