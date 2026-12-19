module
public import EFL13.M32Low.Result
public import EFL13.M34.Profile34
public import EFL13.LowEndpoints
@[expose] public section

namespace EFL13M32Pairs
open Finset EFL13Geometry EFLThreeFivesM25

theorem rank_three_counts {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3) :
    count Q 2 + count Q 3 = Q.card ∧ count Q 2 + 3 * count Q 3 = 78 := by
  have none (k : ℕ) (large : 3 < k) : count Q k = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro L hl
    obtain ⟨hl,eq⟩ := mem_filter.mp hl
    have := rk L hl
    omega
  simpa [none 4 (by decide),none 5 (by decide)] using
    rank_five_counts g.size g.linear g.cover (fun L hl => (rk L hl).trans (by decide))

/-- The gap after nine pairs follows from the count of all 78 point pairs. -/
theorem rank_three_eleven_pairs {Q : Family} (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (few : count Q 2 ≤ 11) : EFL13Completion.Colorable Q := by
  obtain ⟨_,cnt⟩ := rank_three_counts g rk
  have nine : count Q 2 ≤ 9 := by omega
  by_cases low : ∀ z : Fin 13, deg (P Q) z ≤ 4
  · exact EFLM32Low.color_low_pair_degree Q g rk nine low
  push Not at low
  obtain ⟨x,high⟩ := low
  have gp : PairGraph (P Q) := fun _ h => (mem_filter.mp h).2
  have even (z : Fin 13) : deg (P Q) z % 2 = 0 := by have := split_degree g rk z; omega
  have b := EFLOddLines.thrice_degree gp even x
  have ev := even x
  change (P Q).card ≤ 9 at nine
  have exactP : (P Q).card = 9 := by omega
  apply six_hub_colorable g rk exactP _ (show deg (P Q) x = 6 by omega)
  have eq : T Q = Q.filter (·.card = 3) := by
    ext L
    simp only [mem_filter]
    exact ⟨fun ⟨h,lo⟩ => ⟨h,le_antisymm (rk L h) lo⟩,fun ⟨h,sz⟩ => ⟨h,sz.ge⟩⟩
  rw [eq]
  change count Q 3 ≤ 23
  change count Q 2 = 9 at exactP
  omega

theorem rank_three_at_most_33 {Q : Family} (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (small : Q.card ≤ 33) : EFL13Completion.Colorable Q := by
  obtain ⟨lines,pairs⟩ := rank_three_counts g rk
  apply rank_three_eleven_pairs g rk
  omega

end EFL13M32Pairs
