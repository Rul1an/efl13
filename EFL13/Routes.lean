module
public import EFL13.Geometry
public import EFL13.Coverage
@[expose] public section

namespace EFL13Geometry
open Finset EFL13Arithmetic

/-- Dispatch directly on an exact family of subsets. In particular there is no
assumption about the number of pairs counted by the family or its length profile. -/
theorem longOrShortRoute (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (lo : 33 ≤ F.card) (hi : F.card ≤ 54) :
    (∃ A ∈ F, 6 ≤ A.card) ∨ ShortRoute (count F 3) (count F 4) (count F 5) := by
  have h := weighted F size linear cover
  simp only [EFL13Profiles.weight, EFL13Profiles.costs, counts] at h
  have cases := middleRoutesOfDeficit F.card (count F 3) (count F 4) (count F 5)
    (count F 6) (count F 7) (count F 8) (count F 9) (count F 10) (count F 11)
    (count F 12) (count F 13) (by omega) lo hi
  cases cases.2 with
  | inr short => exact Or.inr short.2
  | inl long =>
    left
    by_contra absent
    have zero (k : ℕ) (large : 6 ≤ k) : count F k = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨member, length⟩ := mem_filter.mp hA
      exact absent ⟨A, member, by omega⟩
    simp [zero _ (by decide : 6 ≤ 6), zero _ (by decide : 6 ≤ 7),
      zero _ (by decide : 6 ≤ 8), zero _ (by decide : 6 ≤ 9),
      zero _ (by decide : 6 ≤ 10), zero _ (by decide : 6 ≤ 11),
      zero _ (by decide : 6 ≤ 12)] at long

end EFL13Geometry
