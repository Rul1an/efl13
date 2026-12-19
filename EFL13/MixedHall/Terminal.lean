module
public import EFL13.MixedHall.Replay
@[expose] public section

namespace EFLMixedHall
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star

/-- A terminal pencil of at least six pairs. At six leaves the internal-pair
bound controls the missing colours. Beyond six a base colour has too few points. -/
theorem terminal_pencil (P : Family) (x : Fin 13) (N : EFL13Geometry.Line)
    (many : 6 ≤ N.card) (small : N.card ≤ 12) (center : N.card ≤ (thru P x).card)
    (leaves : ∀ y ∈ N, 0 < (thru P y).card) : ProofRow P ∅ x N (fun _ => 0) := by
  intro U sub non
  have within := mem_powerset.mp sub
  have card := card_le_card within
  let room := 13 - boundDeg P ∅ x
  let b := room+1-U.card
  have zero (y : Fin 13) : (thru (∅ : Family) y).card=0 := by simp [thru]
  have bc : boundDeg P ∅ x = (12 - (thru P x).card)/2 := by simp [boundDeg,tdeg,zero]
  have ten : 10 ≤ room := by dsimp [room];rw [bc];omega
  have enough : N.card ≤ room := by dsimp [room];rw [bc];omega
  have pos : 0 < b := by dsimp [b];omega
  have none : pastBudget ∅ U b = 0 := by simp [pastBudget,zero]
  have need : requiredInc ∅ U b = U.card*b := by simp [requiredInc,none]
  have high (y) (inU : y ∈ U) : boundDeg P ∅ y ≤ 5 := by
    have := leaves y (within inU)
    simp only [boundDeg,tdeg,zero,add_zero]
    omega
  change U.card ≤ room ∧ ((∃ y ∈ U, boundDeg P ∅ y < b+0) ∨
    6*b < requiredInc ∅ U b ∨ (U.powersetCard 2 \ P).card+2*b < requiredInc ∅ U b ∨
    (U.powersetCard 2 \ P).card+6*b < 2*requiredInc ∅ U b)
  refine ⟨card.trans enough,?_⟩
  rw [need]
  by_cases lo : U.card ≤ 5
  · obtain ⟨y,yu⟩ := non
    exact .inl ⟨y,yu,by have := high y yu; dsimp [b]; omega⟩
  by_cases six : U.card=6
  · have limit := card_le_card (sdiff_subset : U.powersetCard 2 \ P ⊆ U.powersetCard 2)
    rw [card_powersetCard,six] at limit
    change (U.powersetCard 2 \ P).card ≤ 15 at limit
    exact .inr (.inr (.inl (by rw [six]; dsimp [b]; rw [six]; omega)))
  · exact .inr (.inl (Nat.mul_lt_mul_of_pos_right (by omega) pos))

end EFLMixedHall
