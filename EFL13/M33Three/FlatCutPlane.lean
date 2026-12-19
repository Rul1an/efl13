module
public import EFL13.M33Three.Cost127Three
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q S : Family} {T A F : Line}

theorem no_plane (lin : Linear Q) (t : count Q 3 = 13) (flat : Flat Q)
    (top : ∀ p, degree Q p ≤ 4) :
    ¬ ∃ F : Line, F.card = 7 ∧ (withinSet Q F).card = 7 := by
  rintro ⟨F,seven,plane⟩
  have co : Fᶜ.card = 6 := by rw [card_compl,Fintype.card_fin,seven]
  have bound (p) (hp : p ∈ Fᶜ) : degree (withinSet Q Fᶜ) p ≤ 2 := by
    have := point_room lin Fᶜ p hp
    omega
  have out := sum_le_sum bound
  rw [inside_sum,sum_const,smul_eq_mul,co] at out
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
  have inner : ∀ p ∈ F, degree (withinSet Q F) p = 3 := by
    intro p hp
    have cap (y) (hy : y ∈ F) : degree (withinSet Q F) y ≤ 3 := by
      have := point_room lin F y hy
      omega
    by_contra ne
    have strict := sum_lt_sum cap ⟨p,hp,lt_of_le_of_ne (cap p hp) ne⟩
    rw [inside_sum,sum_const,smul_eq_mul,seven,plane] at strict
    omega
  have rise := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one] at rise
  have idn := incidence Q F
  rw [← sum_sdiff sub,← sum_sdiff sub',sum_congr rfl ins,sum_const,smul_eq_mul,plane] at idn
  change _ = (∑ T ∈ crosses Q F, (F ∩ T).card) + _ + _ at idn

  have minF (p) (hp : p ∈ F) : 3 ≤ degree Q p := by
    have := deg_mono sub p
    rwa [inner p hp] at this
  have one : (F ∩ high Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨pf,ph⟩ := mem_inter.mp hp
    obtain ⟨qf,qh⟩ := mem_inter.mp hq
    have dp := (mem_filter.mp ph).2
    have dq := (mem_filter.mp qh).2
    by_contra ne
    obtain ⟨sf,sz,_⟩ := reach lin F p (by rw [inner p pf]; decide)
    have all := eq_of_subset_of_card_le sf (by rw [sz,inner p pf,seven])
    obtain ⟨T,ht,qt⟩ := mem_biUnion.mp (show q ∈ support (withinSet Q F) p by rwa [all])
    obtain ⟨tIn,pt⟩ := mem_filter.mp ht
    obtain ⟨tt,tf⟩ := mem_filter.mp (mem_filter.mp tIn).1
    change q ∈ T at qt
    have qe := mem_erase.mpr ⟨Ne.symm ne,qt⟩
    have bound := flat T tt
    rw [← add_sum_erase _ _ pt,← add_sum_erase _ _ qe] at bound
    have low := sum_le_sum (s:=(T.erase p).erase q) (fun r hr =>
      minF r (tf (mem_erase.mp (mem_erase.mp hr).2).2))
    rw [sum_const,smul_eq_mul,card_erase_of_mem qe,card_erase_of_mem pt,(mem_filter.mp tt).2] at low
    omega
  have le (p) (_ : p ∈ F) : degree Q p ≤ 3 + (if 4 ≤ degree Q p then 1 else 0) := by
    have := top p
    split <;> omega
  have total := sum_le_sum le
  have eq : F.filter (fun p => 4 ≤ degree Q p) = F ∩ high Q := by ext; simp [high]
  rw [sum_add_distrib,sum_const,smul_eq_mul,seven,← card_filter,eq] at total
  omega
end EFL13M33Three.Outside.Regular.FlatCut
