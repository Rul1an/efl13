module
public import EFL13.M33Three.Cost129Four
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

structure Data (Q : Family) : Prop where
  lin : Linear Q
  count13 : count Q 3 = 13
  flat : Flat Q
  top : ∀ p, degree Q p ≤ 4
  histogram : hist Q = (0,0,5,3,5)

theorem Data.sizes (d : Data Q) :
    (low Q 2).card = 5 ∧ (normal Q).card = 3 ∧ (low Q 4).card = 5 := by
  have t := d.histogram
  simp only [hist,Prod.mk.injEq] at t
  exact t.2.2

theorem quota (lin : Linear Q) (S : Line) :
    ∑ T ∈ tri Q, Nat.choose (S ∩ T).card 2 ≤ Nat.choose S.card 2 := by
  let W := S.powersetCard 2
  have value (T : Line) : Nat.choose (S ∩ T).card 2 = ∑ P ∈ W, if P ⊆ T then 1 else 0 := by
    rw [← card_powersetCard,← card_filter]
    congr 1
    ext P
    simp only [W,mem_powersetCard,mem_filter,subset_inter_iff]
    tauto
  have each (P) (m : P ∈ W) : (∑ T ∈ tri Q, if P ⊆ T then 1 else 0) ≤ 1 := by
    rw [← card_filter]
    apply card_le_one.mpr
    intro A a B b
    obtain ⟨ta,pa⟩ := mem_filter.mp a
    obtain ⟨tb,pb⟩ := mem_filter.mp b
    by_contra ne
    have := (card_le_card (subset_inter pa pb)).trans (lin A (mem_filter.mp ta).1 B (mem_filter.mp tb).1 ne)
    have := (mem_powersetCard.mp m).2
    omega
  simp_rw [value]
  rw [sum_comm]
  exact (sum_le_sum each).trans (by simp [W])

def price (Q : Family) (T : Line) := (∑ p ∈ T, degree Q p) + (normal Q ∩ T).card
def limit (Q : Family) (T : Line) := 10 + 2 * Nat.choose (normal Q ∩ T).card 2

theorem profile (d : Data Q) (ht : T ∈ tri Q) :
    (∑ p ∈ T, degree Q p) = 6 + (normal Q ∩ T).card + 2 * (low Q 4 ∩ T).card := by
  have h := d.histogram
  simp only [hist,Prod.mk.injEq] at h
  have pt (p) (hp : p ∈ T) : degree Q p =
      2 + (if degree Q p = 3 then 1 else 0) + 2 * (if degree Q p = 4 then 1 else 0) := by
    have notOne : degree Q p ≠ 1 := by
      intro one
      have := card_pos.mpr (show (low Q 1).Nonempty from ⟨p,mem_filter.mpr ⟨mem_univ _,one⟩⟩)
      omega
    have := d.top p
    have : 0 < degree Q p := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,hp⟩⟩
    split_ifs <;> omega
  have tally (v) : (low Q v ∩ T).card = ∑ x ∈ T, if degree Q x = v then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext; simp [low]; tauto
  rw [sum_congr rfl pt,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    (mem_filter.mp ht).2,← mul_sum,← tally 4,← tally 3]
  rfl
end EFL13M33Three.Outside.Regular.Cost127
