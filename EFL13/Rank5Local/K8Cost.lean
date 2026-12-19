module
public import EFL13.Rank5Local.K8CatalogBridge
@[expose] public section

namespace EFLK8Rows
open Finset LL EFL13Rank5 EFLK8Star Encode

/-- Only line counting and the pair-projection hypothesis enter the sum cutoff. -/
theorem sum_budget (g : Space F) (hl : L ∈ F) (five : L.card = 5) (pairs : pairSystem F L) :
    (E F L).card + 2 * (∑ a ∈ L, (row F L a).card) = 40 := by
  have at_anchor (a : P) (ah : a ∈ L) :
      BKW.degL (E F L) a + 2*(row F L a).card = 8 := by
    have budget := left_budget5 g hl five ah
    have cost : ex F L a = 0 := by
      apply sum_eq_zero
      intro M hm
      simp [pairs M (mem_union_left _ (mem_thru.mp hm).1)]
    rw [cost,Nat.add_zero] at budget
    rw [row_card g hl pairs ah]
    exact budget
  have fibres : ∑ a ∈ L, BKW.degL (E F L) a = (E F L).card := by
    have eq : (E F L).filter (fun e => e.1 ∈ L) = E F L := filter_eq_self.mpr (fun e he => (mem_E.mp he).1)
    exact (sum_card_fiberwise_eq_card_filter (E F L) L Prod.fst).trans (congrArg Finset.card eq)
  have total := sum_congr (s₁ := L) rfl at_anchor
  rw [sum_add_distrib,← mul_sum,fibres] at total
  simpa [five] using total

theorem at_least_eight (g : Space F) (hl : fixed ∈ F) (pairs : pairSystem F fixed)
    (empty : row F fixed 4 = ∅) (limit : F.card ≤ 54) :
    8 ≤ ∑ i : Fin 4, (bits (pack F) i).card := by
  have five : fixed.card = 5 := by decide +kernel
  have first := sum_budget g hl five pairs
  have second := cross_budget g pairs hl five
  have lowInj : Function.Injective low := fun _ _ h => Fin.ext (congrArg (fun x : P => x.val) h)
  have n4 : (4 : P) ∉ (univ : Finset (Fin 4)).image low := by decide +kernel
  have all : (∑ a ∈ fixed, (row F fixed a).card) = ∑ i : Fin 4, (bits (pack F) i).card := by
    change (∑ a ∈ insert 4 (univ.image low), (row F fixed a).card) = _
    rw [sum_insert n4,empty,card_empty,Nat.zero_add,sum_image (fun _ _ _ _ h => lowInj h)]
    apply sum_congr rfl
    intro i _
    rw [← rowBits F i,card_image_of_injective _ blocksInj]
  rw [all] at first
  omega

end EFLK8Rows
