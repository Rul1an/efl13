module
public import EFL13.M33Three.PlaneClosed
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Plane
open EFL13Geometry EFL13Completion Finset
variable {Q : Family} {F A B C : Line} {x y z : ℕ}
open Single
variable {S : Family}

theorem all_high (lin : Linear Q) (t : count Q 3 = 13) (b : Balanced Q)
    (absent : ¬ ∃ F : Line, F.card = 7 ∧ (withinSet Q F).card = 7)
    (sub : S ⊆ tri Q) (crit : Critical S) : high S = high Q := by
  have small : S.card ≤ 13 := (card_le_card sub).trans (show (tri Q).card ≤ 13 from t.le)
  have cap (p) := (deg_mono sub p).trans (b.upper p)
  by_cases tiny : S.card ≤ 8
  · obtain ⟨U,us,n,cl⟩ := small_clique sub crit tiny
    exact (absent (clique_support lin (us.trans sub) n cl)).elim
  by_cases hh : (high S).card ≤ 2
  · rcases (spectrum lin sub crit small cap hh).2 with reg|leaf
    · have le (p) : degree S p ≤ 3 := by
        by_contra! big
        have m : p ∈ high S := mem_filter.mpr ⟨mem_univ _,big⟩
        rw [card_eq_zero.mp reg] at m
        exact notMem_empty _ m
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (low Q 2).card by rw [b.twos]; decide)
      have dp := (mem_filter.mp hp).2
      have n : S.card ≤ 12 := by
        have lt := sum_lt_sum (s:=univ) (f:=degree S) (g:=fun _ => 3)
          (fun r _ => le r) ⟨p,mem_univ _,by have := deg_mono sub p; omega⟩
        rw [volume sub,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at lt
        omega
      have up := sum_le_sum (s:=univ) fun r _ => Nat.mul_le_mul_right (degree S r) (le r)
      rw [← mul_sum,volume sub] at up
      have := SixCore.strict lin sub crit (by omega) n
      omega
    obtain ⟨U,us,n,cl⟩ := leaf_clique lin sub crit small cap hh leaf
    exact (absent (clique_support lin (us.trans sub) n cl)).elim
  refine eq_of_subset_of_card_le ?_ (by rw [b.fours]; omega)
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.trans (deg_mono sub p)⟩

theorem retained (b : Balanced Q) (sub : S ⊆ tri Q) (h : high S = high Q)
    (ha : A ∈ tri Q) (x : Fin 13) (hx : x ∈ high Q) (xa : x ∈ A) : A ∈ S := by
  rw [← h] at hx
  have highS : 4 ≤ degree S x := (mem_filter.mp hx).2
  rw [degree,tri_sub sub] at highS
  by_contra miss
  have lt : (S.filter (x ∈ ·)).card < ((tri Q).filter (x ∈ ·)).card :=
    card_lt_card ⟨filter_subset_filter _ sub,fun le => miss
      (mem_filter.mp (le (mem_filter.mpr ⟨ha,xa⟩))).1⟩
  have cap := b.upper x
  unfold degree at cap
  omega

theorem remove (lin : Linear Q) (t : count Q 3 = 13) (b : Balanced Q)
    (absent : ¬ ∃ F : Line, F.card = 7 ∧ (withinSet Q F).card = 7)
    (ha : A ∈ tri Q) (x : Fin 13) (hx : x ∈ high Q) (xa : x ∈ A) :
    Six ((tri Q).erase A) := by
  by_contra no
  obtain ⟨S,ss,crit⟩ := critical_exists no
  have sub := ss.trans (erase_subset _ _)
  have mem := retained b sub (all_high lin t b absent sub crit) ha x hx xa
  exact notMem_erase _ _ (ss mem)

theorem safe (lin : Linear Q) (t : count Q 3 = 13) (b : Balanced Q)
    (absent : ¬ ∃ F : Line, F.card = 7 ∧ (withinSet Q F).card = 7)
    (ha : A ∈ tri Q) (x : Fin 13) (hx : x ∈ high Q) (xa : x ∈ A) :
    Six ((tri Q).erase A) ∧ ∀ S ⊆ tri Q, Critical S → A ∈ S :=
  ⟨remove lin t b absent ha x hx xa,fun _ sub crit =>
    retained b sub (all_high lin t b absent sub crit) ha x hx xa⟩
end EFL13M33Three.Outside.Regular.Plane
