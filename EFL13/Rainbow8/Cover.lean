module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Basic
@[expose] public section

namespace EFLRainbow8

/-- All choices of exactly k entries from a suffix have a common palette. -/
def cover : Nat → List Nat → Nat → Bool
  | 0, _, live => live != 0
  | _+1, [], _ => true
  | k+1, c::cs, live => cover k cs (live &&& c) && cover (k+1) cs live
termination_by structural _ cs _ => cs

@[simp] theorem cover_zero (cs : List Nat) (live : Nat) : cover 0 cs live = (live != 0) := by cases cs <;> rfl

theorem cover_sound {cs picked : List Nat} (sub : picked.Sublist cs) (live : Nat)
    (ok : cover picked.length cs live = true) :
    ∃ r, live.testBit r = true ∧ ∀ c ∈ picked, c.testBit r = true := by
  induction sub generalizing live with
  | slnil =>
    have nz : live ≠ 0 := by simpa [cover] using ok
    have hex : ∃ r, live.testBit r = true := by
      by_contra! h
      apply nz
      apply Nat.eq_of_testBit_eq
      intro i
      simpa using h i
    simpa using hex
  | @cons xs ys a h ih =>
    cases xs with
    | nil => exact ih live (by simpa using ok)
    | cons b bs => exact ih live (Bool.and_eq_true_iff.mp (by simpa only [List.length_cons,cover] using ok)).2
  | @cons_cons xs ys a h ih =>
    have split : cover xs.length ys (live &&& a) = true ∧ cover (xs.length+1) ys live = true := by
      simpa only [List.length_cons,cover,Bool.and_eq_true] using ok
    obtain ⟨r, hr, tail⟩ := ih (live &&& a) split.1
    rw [Nat.testBit_land,Bool.and_eq_true] at hr
    exact ⟨r,hr.1,by simpa [hr.2] using tail⟩

end EFLRainbow8
