module
public import EFL13.BoundedEindstelling
public import EFL13.PairColour
@[expose] public section

namespace EFLLowRank13
open Finset EFLPairs

/-- Bounded rank on thirteen points, without any requirement to cover all pairs. -/
theorem color_up_to_26 (F : Family 13) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (rank : ∀ A ∈ F, A.card ≤ 4) (m : F.card ≤ 26) : ∃ c, Proper F c := by
  obtain ⟨col,bound,proper⟩ := UniverseelLean.kleuring_op_n_punten 13 4 F (by decide)
    size rank linear (by decide) m
  let c (L : Line 13) : Fin 13 := Fin.ofNat 13 (col L)
  refine ⟨c,?_⟩
  intro A ha B hb ne meet eq
  have h := congrArg Fin.val eq
  change col A % 13 = col B % 13 at h
  rw [Nat.mod_eq_of_lt (bound A ha),Nat.mod_eq_of_lt (bound B hb)] at h
  exact proper A ha B hb ne meet h

end EFLLowRank13
