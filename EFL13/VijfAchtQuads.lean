module
public import EFL13.Geometry
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section

namespace EFL13Geometry
open Finset

/-- On 13 points a five-point line leaves room for at most eight other lines
of size at least four. The statement only uses linearity. -/
theorem five_at_most_eight_other_long {Q : Family} (linear : Linear Q)
    {F : Line} (hF : F ∈ Q) (cF : F.card = 5) :
    ((Q.erase F).filter fun L => 4 ≤ L.card).card ≤ 8 := by
  let A := (Q.erase F).filter fun L => 4 ≤ L.card
  let B : Line := univ \ F
  have bcard : B.card = 8 := by
    rw [show B = univ \ F from rfl, card_sdiff_of_subset (subset_univ F), cF]
    decide
  have small (L : Line) (hL : L ∈ A) : 3 ≤ (L \ F).card := by
    have hm := mem_filter.mp hL
    obtain ⟨hne, hq⟩ := mem_erase.mp hm.1
    have hi := linear L hq F hF hne
    have hc := card_sdiff_add_card_inter L F
    omega
  have point (x : Fin 13) (hx : x ∈ B) :
      (A.filter fun L => x ∈ L).card ≤ 3 := by
    let S := A.filter fun L => x ∈ L
    let outside (L : Line) := (L \ F).erase x
    have outside_card (L : Line) (hL : L ∈ S) : 2 ≤ (outside L).card := by
      obtain ⟨ha, hxL⟩ := mem_filter.mp hL
      have lo := small L ha
      change ((L \ F).erase x).card ≥ 2
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hxL, (mem_sdiff.mp hx).2⟩)]
      omega
    have disjoint : (S : Set Line).PairwiseDisjoint outside := by
      intro L hL M hM hne
      refine disjoint_left.mpr ?_
      intro y hyL hyM
      have yl := mem_erase.mp hyL
      have ym := mem_erase.mp hyM
      have hl := mem_filter.mp (mem_coe.mp hL)
      have hm := mem_filter.mp (mem_coe.mp hM)
      have ql := (mem_erase.mp (mem_filter.mp hl.1).1).2
      have qm := (mem_erase.mp (mem_filter.mp hm.1).1).2
      have sub : ({x,y} : Line) ⊆ L ∩ M := insert_subset_iff.mpr
        ⟨mem_inter.mpr ⟨hl.2, hm.2⟩, singleton_subset_iff.mpr
          (mem_inter.mpr ⟨(mem_sdiff.mp yl.2).1, (mem_sdiff.mp ym.2).1⟩)⟩
      have b := card_le_card sub
      rw [card_pair yl.1.symm] at b
      have hi := linear L ql M qm hne
      omega
    have subset : S.biUnion outside ⊆ B.erase x := by
      intro y hy
      obtain ⟨L, _, hyL⟩ := mem_biUnion.mp hy
      obtain ⟨hne, hyL⟩ := mem_erase.mp hyL
      exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hyL).2⟩⟩
    have hi := card_le_card subset
    rw [card_biUnion disjoint, card_erase_of_mem hx, bcard] at hi
    have lo := sum_le_sum outside_card
    rw [sum_const, nsmul_eq_mul] at lo
    simp only [Nat.cast_id] at lo
    change S.card ≤ 3
    omega
  have incidence :
      (∑ L ∈ A, (L \ F).card) = ∑ x ∈ B, (A.filter fun L => x ∈ L).card := by
    have e (L : Line) : L \ F = B.filter (fun x => x ∈ L) := by
      ext x
      simp [B, and_comm]
    simp only [e, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  have low := sum_le_sum small
  have high := sum_le_sum point
  rw [incidence, sum_const, nsmul_eq_mul, Nat.cast_id] at low
  rw [sum_const, bcard] at high
  change A.card ≤ 8
  change (∑ x ∈ B, (A.filter fun L => x ∈ L).card) ≤ 24 at high
  omega

theorem five_at_most_eight_quads {Q : Family} (linear : Linear Q)
    {F : Line} (hF : F ∈ Q) (cF : F.card = 5) : count Q 4 ≤ 8 := by
  apply le_trans _ (five_at_most_eight_other_long linear hF cF)
  apply card_le_card
  intro L hL
  obtain ⟨hQ, h4⟩ := mem_filter.mp hL
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => by rw [he, cF] at h4; contradiction, hQ⟩,
    by omega⟩


private def anchor : Line := {8,9,10,11,12}

/-- The eight exterior triples are the translates of {0,1,3} modulo 8.
Opposite translates are disjoint and can share an anchor point. -/
private def sharpFamily : Family := {
  anchor, {0,1,3,8}, {1,2,4,9}, {2,3,5,10}, {3,4,6,11},
  {4,5,7,8}, {5,6,0,9}, {6,7,1,10}, {7,0,2,11}}

set_option maxHeartbeats 2000000 in
/-- Eight four-point lines and a five-point line can coexist on 13 points. -/
theorem five_eight_quads_sharp :
    ∃ Q : Family, Linear Q ∧ count Q 5 = 1 ∧ count Q 4 = 8 := by
  refine ⟨sharpFamily, ?_, by decide, by decide⟩
  have check : ∀ L ∈ sharpFamily, ∀ M ∈ sharpFamily,
      decide (L ≠ M → (L ∩ M).card ≤ 1) = true := by
    simp only [sharpFamily, forall_mem_insert, mem_singleton, forall_eq]
    repeat' apply And.intro
    all_goals decide
  intro L hL M hM
  exact of_decide_eq_true (check L hL M hM)


end EFL13Geometry
