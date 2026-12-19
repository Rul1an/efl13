module
public import EFL13.M33Three.FlatCutPlane
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q S : Family} {T A F : Line}

theorem clear (lin : Linear Q) (t : count Q 3 = 13) (flat : Flat Q)
    (top : ∀ p, degree Q p ≤ 4) (sub : S ⊆ tri Q) (small : S.card ≤ 12)
    (crit : Critical S) (hh : (high S).card ≤ 2) : False := by
  have absent := no_plane lin t flat top
  have cap (p) := (deg_mono sub p).trans (top p)
  have size : S.card ≤ 13 := by omega
  by_cases tiny : S.card ≤ 8
  · obtain ⟨U,us,n,cl⟩ := small_clique sub crit tiny
    exact absent (clique_support lin (us.trans sub) n cl)
  rcases (spectrum lin sub crit size cap hh).2 with reg|leaf
  · have le (p) : degree S p ≤ 3 := by
      by_contra! big
      have m : p ∈ high S := mem_filter.mpr ⟨mem_univ _,big⟩
      rw [card_eq_zero.mp reg] at m
      exact notMem_empty _ m
    have up := sum_le_sum (s:=univ) fun r _ => Nat.mul_le_mul_right (degree S r) (le r)
    rw [← mul_sum,volume sub] at up
    have := SixCore.strict lin sub crit (by omega) small
    omega
  obtain ⟨U,us,n,cl⟩ := leaf_clique lin sub crit size cap hh leaf
  exact (absent (clique_support lin (us.trans sub) n cl)).elim

theorem six_after (lin : Linear Q) (t : count Q 3 = 13) (flat : Flat Q)
    (top : ∀ p, degree Q p ≤ 4) (ht : T ∈ tri Q) (cut : (high Q \ T).card ≤ 2) :
    Six ((tri Q).erase T) := by
  by_contra no
  obtain ⟨S,ss,crit⟩ := critical_exists no
  have sub := ss.trans (erase_subset _ _)
  have n : (tri Q).card = 13 := t
  have sm := card_le_card ss
  rw [card_erase_of_mem ht,n] at sm
  apply clear lin t flat top sub sm crit
  refine (card_le_card ?_).trans cut
  intro p hp
  have big := (mem_filter.mp hp).2
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,big.trans (deg_mono sub p)⟩,?_⟩
  intro pt
  have lt : (S.filter (p ∈ ·)).card < ((tri Q).filter (p ∈ ·)).card :=
    card_lt_card ⟨filter_subset_filter _ sub,fun le => notMem_erase _ _
      (ss (mem_filter.mp (le (mem_filter.mpr ⟨ht,pt⟩))).1)⟩
  have cap := top p
  unfold degree at big cap
  rw [tri_sub sub] at big
  omega
end EFL13M33Three.Outside.Regular.FlatCut
