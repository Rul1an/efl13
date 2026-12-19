module
public import EFL13.M33Three.SinglePins
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Single
open EFL13Geometry EFL13Completion Finset
variable {Q K S R : Family} {h k x y : Fin 13} {X Y T : Line}
def high (S : Family) : Line := univ.filter (fun p => 4 ≤ degree S p)
def low (S : Family) (n : ℕ) : Line := univ.filter (fun p => degree S p = n)

theorem pin (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (cap : ∀ p, degree S p ≤ 4) (hh : (high S).card ≤ 2) (p : Fin 13) (one : degree S p = 1) :
      ∃ T ∈ S, high S = T.erase p ∧ p ∈ T := by
    unfold high at *
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < ((tri S).filter (p ∈ ·)).card from
      show 0 < degree S p by omega)
    obtain ⟨tt,pt⟩ := mem_filter.mp ht
    have st := tri_sub sub ▸ tt
    have size : (T.erase p).card = 2 := by
      rw [card_erase_of_mem pt,(mem_filter.mp (sub st)).2]
    have score := crit.large T st
    have eq := touch_score lin sub st
    rw [← add_sum_erase _ _ pt,one] at eq
    refine ⟨T,st,Eq.symm (eq_of_subset_of_card_le ?_ (by omega)),pt⟩
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have le := sum_le_sum (s:=(T.erase p).erase x) (fun y _ =>
      cap y)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,size] at le
    rw [← add_sum_erase _ _ hx] at eq
    omega

theorem leaves_bound (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (cap : ∀ p, degree S p ≤ 4) (hh : (high S).card ≤ 2) : (low S 1).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨T,st,ht,xt⟩ := pin lin sub crit cap hh x (mem_filter.mp hx).2
  obtain ⟨U,su,hu,yu⟩ := pin lin sub crit cap hh y (mem_filter.mp hy).2
  have same : T = U := by
    by_contra ne
    have inc : high S ⊆ T ∩ U := subset_inter (ht.symm ▸ erase_subset x T) (hu.symm ▸ erase_subset y U)
    have le := (card_le_card inc).trans (lin T (mem_filter.mp (sub st)).1 U (mem_filter.mp (sub su)).1 ne)
    rw [ht,card_erase_of_mem xt,(mem_filter.mp (sub st)).2] at le
    omega
  subst U
  by_contra ne
  have yH : y ∈ high S := ht.symm ▸ mem_erase.mpr ⟨Ne.symm ne,yu⟩
  rw [hu] at yH
  exact notMem_erase _ _ yH

end EFL13M33Three.Outside.Regular.Single
