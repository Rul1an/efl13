module
public import EFL13.M33Three.HubSize
public import EFL13.M33Three.WideFull
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {h p : Fin 13}
theorem Hub.border_two (u : Hub Q h)
    (sub : S ⊆ tri Q) (eq : (used S).card = S.card) : (border Q S).card ≤ 2 := by
  have within : ∑ p ∈ used S, degree S p = 3*S.card := by
    rw [← volume sub]
    apply sum_subset (subset_univ _)
    intro p _ h
    simp [used] at h
    exact h
  have top := sum_le_sum_of_subset_of_nonneg (f:=fun p => degree Q p - 3)
    (subset_univ (used S)) (fun _ _ _ => Nat.zero_le _)
  have excess := top.trans u.excess
  have le := sum_le_sum (s:=used S) (fun p _ => show
    degree S p + (if degree S p < degree Q p then 1 else 0) ≤ 3 + (degree Q p - 3) from by
      have := deg_mono sub p
      split <;> omega)
  rw [sum_add_distrib,sum_add_distrib,within,sum_const,smul_eq_mul,← card_filter,eq] at le
  unfold border
  omega

theorem Hub.external (lin : Linear Q) (u : Hub Q h)
    (sub : S ⊆ tri Q) (eq : (used S).card = S.card) (p) (hp : p ∈ (used S)ᶜ) :
    2 * degree Q p + 1 ≤ (used S)ᶜ.card + 2 := by
  have le : support Q p ⊆ (used S)ᶜ ∪ border Q S := by
    intro x hx
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx
    obtain ⟨tq,pt⟩ := mem_filter.mp ht
    by_cases active : x ∈ used S
    · refine mem_union_right _ (mem_filter.mpr ⟨active,?_⟩)
      unfold degree
      apply card_lt_card
      refine ⟨filter_subset_filter _ ((tri_sub sub).symm ▸ sub),fun inv => ?_⟩
      have st := (mem_filter.mp (inv (mem_filter.mpr ⟨tq,xt⟩))).1
      exact mem_compl.mp hp (mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨T,mem_filter.mpr ⟨st,pt⟩⟩⟩)
    exact mem_union_left _ (mem_compl.mpr active)
  have bound := (card_le_card le).trans (card_union_le _ _)
  rw [support_size lin p (by have := u.min p; omega)] at bound
  exact bound.trans (Nat.add_le_add_left (u.border_two sub eq) _)

theorem Hub.colour (u : Hub Q h) (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13) : Colorable Q := by
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have point (p : Fin 13) (_ : p ∈ univ) :
      degree Q p + (if degree Q p = 2 then 1 else 0) = 3 + (if p = h then 2 else 0) := by
    by_cases ph : p = h
    · simp [ph,u.five]
    have := u.min p
    have := u.rest p ph
    split_ifs <;> omega
  have eq := sum_congr rfl point
  rw [sum_add_distrib,sum_add_distrib,total,← card_filter,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin,sum_ite_eq',ite_eq_left (mem_univ h)] at eq
  obtain ⟨x,y,ne,low⟩ := card_eq_two.mp
    (show (univ.filter fun p => degree Q p = 2).card = 2 by omega)
  have lx (p) : degree Q p = 2 ↔ p = x ∨ p = y := by simpa using Finset.ext_iff.mp low p
  have dx := (lx x).mpr (.inl rfl)
  by_cases ok : Six (tri Q)
  · refine low_extend lin sz cov cap ne dx ((lx y).mpr (.inr rfl)) ?_ h h (fun p ph _ => u.rest p ph) ok
    intro p px py
    have := u.min p
    have no : degree Q p ≠ 2 := fun e => ((lx p).mp e).elim px py
    omega
  obtain ⟨S,sub,crit⟩ := critical_exists ok
  by_cases small : S.card ≤ 8
  · obtain ⟨U,us,seven,clique⟩ := small_clique sub crit small
    obtain ⟨F,card,plane⟩ := clique_support lin (us.trans sub) seven clique
    exact Wide.fano_colour lin sz cap t u.excess card plane
  have hi : S.card ≤ 12 := by
    by_contra! big
    change (tri Q).card = 13 at t
    have same := eq_of_subset_of_card_le sub (by omega)
    have no := u.no_two lin sub crit (show x ≠ h from fun e => by rw [e,u.five] at dx; omega)
    apply no
    unfold degree
    rw [tri_sub sub,same]
    exact dx
  obtain ⟨size,big⟩ := u.size lin sub crit (by omega) hi
  have outside : (used S)ᶜ.card = 13 - S.card := by rw [card_compl,size,Fintype.card_fin]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (used S)ᶜ.card by omega)
  have := u.external lin sub size p hp
  have := u.min p
  omega
end EFL13M33Three.Outside.Regular
