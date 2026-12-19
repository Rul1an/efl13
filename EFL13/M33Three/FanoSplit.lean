module
public import EFL13.M33Three.TwoLowEnergy
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q A : Family} {F : Line}
def withinSet (Q : Family) (F : Line) := (tri Q).filter (· ⊆ F)
def crosses (Q : Family) (F : Line) := (tri Q \ withinSet Q F) \ withinSet Q Fᶜ

theorem tri_within (Q : Family) (F : Line) : tri (withinSet Q F) = withinSet Q F :=
  filter_eq_self.mpr fun _ h => (mem_filter.mp (mem_filter.mp h).1).2

theorem point_room (lin : Linear Q) (F : Line) (p : Fin 13) (hp : p ∈ F) :
    2 * degree (withinSet Q F) p + 1 ≤ F.card := by
  by_cases pos : 0 < degree (withinSet Q F) p
  · have sub : withinSet Q F ⊆ Q := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    have la : Linear (withinSet Q F) := fun T ht U hu => lin T (sub ht) U (sub hu)
    have incl : support (withinSet Q F) p ⊆ F := by
      intro z hz
      obtain ⟨T,ht,zt⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2 zt
    rw [← support_size la p pos]
    exact card_le_card incl
  have := card_pos.mpr (show F.Nonempty from ⟨p,hp⟩)
  omega

theorem inside_sum (Q : Family) (F : Line) :
    ∑ p ∈ F, degree (withinSet Q F) p = (withinSet Q F).card * 3 := by
  rw [incidence,tri_within]
  have step (T) (ht : T ∈ withinSet Q F) : (F ∩ T).card = 3 := by
    obtain ⟨tt,tf⟩ := mem_filter.mp ht
    rw [inter_eq_right.mpr tf,(mem_filter.mp tt).2]
  rw [sum_congr rfl step,sum_const,smul_eq_mul]

theorem total_excess (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122) :
    ∑ p : Fin 13, (degree Q p - 3) ≤ 2 := by
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have tab : ∀ i : Fin 7, 5*i.val + 2*(i.val-3) ≤ i.val*i.val + 6 := by decide +kernel
  have le := sum_le_sum (s:=univ) (fun p _ => tab ⟨degree Q p,Nat.lt_succ_of_le (degree_le_six lin p)⟩)
  simp only [sum_add_distrib,← mul_sum,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at le
  unfold energy at hi
  omega

theorem fano_split (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122)
    (seven : F.card = 7) (plane : (withinSet Q F).card = 7) :
    (withinSet Q Fᶜ).card = 4 ∧ (crosses Q F).card = 2 ∧
      (∀ T ∈ crosses Q F, (F ∩ T).card = 1) ∧
      (∀ p ∈ Fᶜ, degree (withinSet Q Fᶜ) p = 2) ∧ (∀ p ∈ F, degree (withinSet Q F) p = 3) := by
  have co : Fᶜ.card = 6 := by rw [card_compl,Fintype.card_fin,seven]
  have bound (p) (hp : p ∈ Fᶜ) : degree (withinSet Q Fᶜ) p ≤ 2 := by
    have := point_room lin Fᶜ p hp
    omega
  have out := sum_le_sum bound
  rw [inside_sum,sum_const,smul_eq_mul,co] at out
  have le : ∑ p ∈ F, degree Q p ≤ 23 := by
    have step (p) (_ : p ∈ F) : degree Q p ≤ 3 + (degree Q p - 3) := by omega
    have h := sum_le_sum step
    rw [sum_add_distrib,sum_const,smul_eq_mul,seven] at h
    have a := (sum_le_sum_of_subset_of_nonneg (f:=fun p => degree Q p - 3) (subset_univ F)
      (by intros; exact Nat.zero_le _)).trans (total_excess lin t hi)
    omega
  have sub : withinSet Q F ⊆ tri Q := filter_subset _ _
  have sub' : withinSet Q Fᶜ ⊆ tri Q \ withinSet Q F := by
    intro T ht
    obtain ⟨tq,tf⟩ := mem_filter.mp ht
    refine mem_sdiff.mpr ⟨tq,fun hf => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [(mem_filter.mp tq).2]; decide)
    exact mem_compl.mp (tf hx) ((mem_filter.mp hf).2 hx)
  have size : (crosses Q F).card = 13 - 7 - (withinSet Q Fᶜ).card := by
    change (tri Q).card = 13 at t
    rw [crosses,card_sdiff_of_subset sub',card_sdiff_of_subset sub,t,plane]
  have each (T) (ht : T ∈ crosses Q F) : 1 ≤ (F ∩ T).card := by
    by_contra! no
    apply (mem_sdiff.mp ht).2
    refine mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp ht).1).1,fun p pt => mem_compl.mpr (fun pf => ?_)⟩
    have := card_pos.mpr (show (F ∩ T).Nonempty from ⟨p,mem_inter.mpr ⟨pf,pt⟩⟩)
    omega
  have ins (T) (ht : T ∈ withinSet Q F) : (F ∩ T).card = 3 := by
    obtain ⟨tq,tf⟩ := mem_filter.mp ht
    rw [inter_eq_right.mpr tf,(mem_filter.mp tq).2]
  rw [incidence,← sum_sdiff sub,← sum_sdiff sub',sum_congr rfl ins,sum_const,smul_eq_mul,plane] at le
  change (∑ T ∈ crosses Q F, (F ∩ T).card) + _ + _ ≤ 23 at le
  have rise := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one] at rise
  have four : (withinSet Q Fᶜ).card = 4 := by omega
  have two : (crosses Q F).card = 2 := by omega
  refine ⟨four,two,?_,?_,?_⟩
  · intro T ht
    by_contra ne
    have strict := sum_lt_sum each ⟨T,ht,lt_of_le_of_ne (each T ht) (Ne.symm ne)⟩
    rw [sum_const,smul_eq_mul,mul_one] at strict
    omega
  · intro p hp
    by_contra ne
    have strict := sum_lt_sum bound ⟨p,hp,lt_of_le_of_ne (bound p hp) ne⟩
    rw [inside_sum,sum_const,smul_eq_mul,co,four] at strict
    omega
  · intro p hp
    have cap (y) (hy : y ∈ F) : degree (withinSet Q F) y ≤ 3 := by
      have := point_room lin F y hy
      omega
    by_contra ne
    have strict := sum_lt_sum cap ⟨p,hp,lt_of_le_of_ne (cap p hp) ne⟩
    rw [inside_sum,sum_const,smul_eq_mul,seven,plane] at strict
    omega
end EFL13M33Three.Outside.Regular
