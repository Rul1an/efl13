module
public import EFL13.M36.PairedOverlaps
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs

/-- Distinct triples spend disjoint internal pairs of U, even when U is a proper subset. -/
theorem internal_pairs {Q S : Family} (g : EFLLeeg15.Lineair Q) (sub : S ⊆ T Q)
    (U : EFL13Geometry.Line) :
    ∑ L ∈ S, (L ∩ U).card.choose 2 ≤ (U.powersetCard 2 \ P Q).card := by
  let f (L : EFL13Geometry.Line) := (L ∩ U).powersetCard 2
  have dis : (S : Set EFL13Geometry.Line).PairwiseDisjoint f := by
    intro L l M m ne
    apply disjoint_left.mpr
    intro Z zl zm
    obtain ⟨hl,sz⟩ := mem_powersetCard.mp zl
    obtain ⟨hm,_⟩ := mem_powersetCard.mp zm
    have low := card_le_card (subset_inter (hl.trans inter_subset_left) (hm.trans inter_subset_left))
    have high := g.linear L (mem_filter.mp (sub l)).1 M (mem_filter.mp (sub m)).1 ne
    omega
  have inc : S.biUnion f ⊆ U.powersetCard 2 \ P Q := by
    intro Z z
    obtain ⟨L,l,hit⟩ := mem_biUnion.mp z
    obtain ⟨hl,sz⟩ := mem_powersetCard.mp hit
    have lt := mem_filter.mp (sub l)
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hl.trans inter_subset_right,sz⟩,?_⟩
    intro pp
    have ne : Z ≠ L := by rintro rfl; omega
    have high := g.linear Z (mem_filter.mp pp).1 L lt.1 ne
    have low := card_le_card (subset_inter (Subset.rfl : Z ⊆ Z) (hl.trans inter_subset_left))
    omega
  have bound := card_le_card inc
  rw [card_biUnion dis] at bound
  simpa only [f,card_powersetCard] using bound

def incidences (S : Family) (U : EFL13Geometry.Line) := ∑ L ∈ S, (L ∩ U).card

/-- All three Hall budgets follow by summing the inequalities for one triple. -/
theorem incidence_budget {Q S : Family} (g : EFLLeeg15.Lineair Q) (sub : S ⊆ T Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (U : EFL13Geometry.Line) {b : Nat} (few : S.card ≤ 2*b) :
    let I := incidences S U
    let A := (U.powersetCard 2 \ P Q).card
    I ≤ 6*b ∧ I ≤ A+2*b ∧ 2*I ≤ A+6*b := by
  have local_bounds (L) (l : L ∈ S) :
      let j := (L ∩ U).card
      j ≤ 3 ∧ j ≤ j.choose 2 + 1 ∧ 2*j ≤ j.choose 2 + 3 := by
    let j := (L ∩ U).card
    have d : j ≤ 3 := (card_le_card inter_subset_left).trans (rk _ (mem_filter.mp (sub l)).1)
    change j ≤ 3 ∧ j ≤ j.choose 2 + 1 ∧ 2*j ≤ j.choose 2 + 3
    interval_cases j <;> decide
  have s₁ := sum_le_sum (s := S) (fun L l => (local_bounds L l).1)
  have s₂ := sum_le_sum (s := S) (fun L l => (local_bounds L l).2.1)
  have s₃ := sum_le_sum (s := S) (fun L l => (local_bounds L l).2.2)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← mul_sum] at s₁ s₂ s₃
  have cap := internal_pairs g sub U
  dsimp only [incidences]
  omega

/-- A set of b colours in a paired colouring selects at most 2b triples. -/
theorem short_color_classes {T : Family} {c : EFL13Geometry.Line → Nat}
    (h : PairFib T c) (B : Finset Nat) :
    (T.filter (fun L => c L ∈ B)).card ≤ 2*B.card := by
  let S := T.filter (fun L => c L ∈ B)
  have small (i : Nat) : (S.filter (fun L => c L = i)).card ≤ 2 := by
    let A := S.filter (fun L => c L = i)
    change A.card ≤ 2
    by_contra! big
    obtain ⟨a,ma⟩ := card_pos.mp (show 0 < A.card by omega)
    have er := card_erase_of_mem ma
    obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < (A.erase a).card by omega)
    have aux (z) (hz : z ∈ A) : z ∈ T ∧ c z = i := ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
    obtain ⟨al,ac⟩ := aux a ma
    obtain ⟨pl,pc⟩ := aux p (mem_of_mem_erase hp)
    obtain ⟨ql,qc⟩ := aux q (mem_of_mem_erase hq)
    rcases h a al p pl q ql (ac.trans pc.symm) (ac.trans qc.symm) with e | e | e
    · exact (mem_erase.mp hp).1 e.symm
    · exact (mem_erase.mp hq).1 e.symm
    · exact pq e
  have maps (L) (l : L ∈ S) : c L ∈ B := (mem_filter.mp l).2
  change S.card ≤ _
  rw [card_eq_sum_card_fiberwise maps]
  exact (sum_le_sum (s := B) (fun i _ => small i)).trans_eq (by simp [Nat.mul_comm])
end EFLM36Star
