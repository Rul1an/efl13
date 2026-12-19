module
public import EFL13.M33Three.CoreClosed
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {h p : Fin 13}

structure Hub (Q : Family) (h : Fin 13) : Prop where
  five : degree Q h = 5
  rest : ∀ p, p ≠ h → degree Q p ≤ 3
  min : ∀ p, 2 ≤ degree Q p

theorem Hub.excess (u : Hub Q h) : ∑ p : Fin 13, (degree Q p - 3) ≤ 2 := by
  rw [← add_sum_erase _ _ (mem_univ h),u.five]
  have zero : ∑ p ∈ univ.erase h, (degree Q p - 3) = 0 :=
    sum_eq_zero fun p hp => Nat.sub_eq_zero_of_le (u.rest p (mem_erase.mp hp).1)
  rw [zero]

theorem Hub.off (u : Hub Q h) (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    {T} (st : T ∈ S) (miss : h ∉ T) :
    (touch S T).card = 6 ∧ ∀ z ∈ T, degree S z = 3 := by
  have cap (p) (hp : p ∈ T) := (deg_mono sub p).trans (u.rest p (fun e => miss (e ▸ hp)))
  have top := sum_le_sum cap
  have eq := touch_score lin sub st
  have low := crit.large T st
  rw [sum_const,smul_eq_mul,(mem_filter.mp (sub st)).2] at top
  refine ⟨by omega,fun z hz => ?_⟩
  have up := sum_le_sum (s:=T.erase z) fun p hp => cap p (mem_erase.mp hp).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz,(mem_filter.mp (sub st)).2] at up
  rw [← add_sum_erase _ _ hz] at eq
  have := cap z hz
  omega

theorem Hub.no_two (u : Hub Q h) (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (ph : p ≠ h) : degree S p ≠ 2 := by
  intro two
  obtain ⟨T,U,ne,eq⟩ := card_eq_two.mp (show ((tri S).filter (p ∈ ·)).card = 2 from two)
  have both (X) (hx : X ∈ ({T,U} : Family)) : X ∈ S ∧ p ∈ X ∧ h ∈ X := by
    rw [← eq,mem_filter,tri_sub sub] at hx
    refine ⟨hx.1,hx.2,?_⟩
    by_contra miss
    have := (u.off lin sub crit hx.1 miss).2 p hx.2
    omega
  obtain ⟨st,pt,ht⟩ := both T (by simp)
  obtain ⟨su,pu,hu⟩ := both U (by simp)
  exact ph (lone_inter lin (sub st) (sub su) ne ht hu pt pu)

def star (S : Family) (h : Fin 13) := S.filter (h ∈ ·)
def tips (S : Family) (h : Fin 13) := (star S h).filter (fun T => (touch S T).card = 6)
def leaves (S : Family) := univ.filter (fun p => degree S p = 1)

theorem Hub.leaves (u : Hub Q h) (lin : Linear Q) (sub : S ⊆ tri Q)
    (crit : Critical S) (dh : 4 ≤ degree S h) :
    (Regular.leaves S).card ≤ (tips S h).card ∧ (0 < (Regular.leaves S).card → degree S h = 5) := by
  have own (p) (hp : p ∈ Regular.leaves S) :
      ∃ T ∈ tips S h, p ∈ T ∧ degree S h = 5 ∧ ∀ y ∈ T, y ≠ h → y ≠ p → degree S y = 3 := by
    have dp := (mem_filter.mp hp).2
    have ph : p ≠ h := fun e => by rw [e] at dp; omega
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < ((tri S).filter (p ∈ ·)).card from
      show 0 < degree S p by omega)
    rw [mem_filter,tri_sub sub] at ht
    obtain ⟨st,pt⟩ := ht
    have hh : h ∈ T := by
      by_contra miss
      have := (u.off lin sub crit st miss).2 p pt
      omega
    have pe := mem_erase.mpr ⟨ph,pt⟩
    obtain ⟨z,hz⟩ := card_eq_one.mp (show ((T.erase h).erase p).card = 1 by
      rw [card_erase_of_mem pe,card_erase_of_mem hh,(mem_filter.mp (sub st)).2])
    have zp : z ∈ (T.erase h).erase p := hz.symm ▸ mem_singleton_self _
    have up := (deg_mono sub z).trans (u.rest z (mem_erase.mp (mem_erase.mp zp).2).1)
    have th := (deg_mono sub h).trans u.five.le
    have eq := touch_score lin sub st
    rw [← add_sum_erase _ _ hh,← add_sum_erase _ _ pe,hz,sum_singleton,dp] at eq
    have := crit.large T st
    refine ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨st,hh⟩,by omega⟩,pt,by omega,?_⟩
    intro y yt yh yp
    have yz := mem_erase.mpr ⟨yp,mem_erase.mpr ⟨yh,yt⟩⟩
    rw [hz,mem_singleton] at yz
    rw [yz]; omega
  choose v hv using own
  refine ⟨?_,fun pos => ?_⟩
  swap
  ·
    obtain ⟨p,hp⟩ := card_pos.mp pos
    exact (hv p hp).2.2.1
  apply card_le_card_of_injOn (fun p => if e : p ∈ Regular.leaves S then v p e else ∅)
  · intro p hp
    change p ∈ Regular.leaves S at hp
    simp only [dite_eq_left hp]
    exact (hv p hp).1
  intro p hp q hq same
  change p ∈ Regular.leaves S at hp
  change q ∈ Regular.leaves S at hq
  simp only [dite_eq_left hp,dite_eq_left hq] at same
  have dq := (mem_filter.mp hq).2
  by_contra ne
  have qh : q ≠ h := fun e => by rw [e] at dq; omega
  have := (hv p hp).2.2.2 q (same.symm ▸ (hv q hq).2.1) qh (Ne.symm ne)
  omega
end EFL13M33Three.Outside.Regular
