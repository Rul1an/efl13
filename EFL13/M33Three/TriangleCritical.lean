module
public import EFL13.M33Three.TriangleExtend
@[expose] public section
namespace EFL13M33Three.Outside.Regular.TripleLow
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S : Family} {x y z : Fin 13} {c : Line → Fin 6}

def Difficult (Q : Family) : Prop :=
  Balanced Q ∧ ¬ Six (tri Q) ∧
  ((∃ F : Line, F.card = 7 ∧ (withinSet Q F).card = 7) ∨
    ∃ S ⊆ tri Q, Critical S ∧ 9 ≤ S.card ∧ S.card ≤ 13 ∧ high S = high Q)

theorem structure_of (lin : Linear Q) (t : count Q 3 = 13) (b : Balanced Q)
    (no : ¬ Six (tri Q)) : Difficult Q := by
  refine ⟨b,no,?_⟩
  obtain ⟨S,sub,crit⟩ := critical_exists no
  have small : S.card ≤ 13 := (card_le_card sub).trans (show (tri Q).card ≤ 13 from t.le)
  have cap (p) := (deg_mono sub p).trans (b.upper p)
  by_cases tiny : S.card ≤ 8
  · obtain ⟨U,us,n,cl⟩ := small_clique sub crit tiny
    exact .inl (clique_support lin (us.trans sub) n cl)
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
    exact .inl (clique_support lin (us.trans sub) n cl)
  right
  refine ⟨S,sub,crit,by omega,small,eq_of_subset_of_card_le ?_ (by rw [b.fours]; omega)⟩
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.trans (deg_mono sub p)⟩

theorem reduce (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : Pivot Q → (125 ≤ energy Q ∨ Difficult Q) → Colorable Q) : Colorable Q := by
  apply Single.reduce lin sz cov cap t
  intro piv why
  rcases why with big|b
  · exact solve piv (.inl big)
  by_cases ok : Six (tri Q)
  · exact extend b lin sz cov cap ok
  exact solve piv (.inr (structure_of lin t b ok))
end EFL13M33Three.Outside.Regular.TripleLow
