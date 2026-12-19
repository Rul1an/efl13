module
public import EFL13.M33Three.LeafPentZero
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

theorem uniqueCount (t : count Q 3 = 11) (dx : degree Q x = 5)
    (low : ∀ p, p ≠ x → degree Q p ≤ 3) :
    3 * number Q 0 + 2 * number Q 1 + number Q 2 = 8 ∧
    number Q 0 + number Q 1 + number Q 2 + number Q 3 = 12 := by
  have total : ∑ p : P, degree Q p = 33 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 11 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have eq (p : P) (_ : p ∈ univ) : degree Q p + 3 * (if degree Q p = 0 then 1 else 0) +
      2 * (if degree Q p = 1 then 1 else 0) + (if degree Q p = 2 then 1 else 0) =
      3 + 2 * (if p = x then 1 else 0) := by
    by_cases px : p = x
    · subst p; simp [dx]
    have := low p px
    rw [ite_eq_right px]
    split_ifs <;> omega
  have eq' (p : P) (_ : p ∈ univ) : (1 : ℕ) =
      (if degree Q p = 0 then 1 else 0) + (if degree Q p = 1 then 1 else 0) +
      (if degree Q p = 2 then 1 else 0) + (if degree Q p = 3 then 1 else 0) +
      (if p = x then 1 else 0) := by
    by_cases px : p = x
    · subst p; simp [dx]
    have := low p px
    rw [ite_eq_right px]
    split_ifs <;> omega
  have single : ∑ p : P, (if p = x then 1 else 0 : ℕ) = 1 := by simp
  have a := sum_congr (s₁:=univ) rfl eq
  have b := sum_congr (s₁:=univ) rfl eq'
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,total,← mul_sum,← mul_sum,
      sum_add_distrib,← mul_sum,single,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      ← card_filter,← card_filter,← card_filter] at a
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
      sum_add_distrib,sum_add_distrib,single,← card_filter,← card_filter,← card_filter,← card_filter] at b
  change 33 + 3 * number Q 0 + 2 * number Q 1 + number Q 2 = 13 * 3 + 2 * 1 at a
  change 13*1 = number Q 0 + number Q 1 + number Q 2 + number Q 3 + 1 at b
  omega

theorem noneOfCount {k} (zero : number Q k = 0) (p) : degree Q p ≠ k := by
  intro m
  have a : p ∈ univ.filter (fun x => degree Q x = k) := mem_filter.mpr ⟨mem_univ _,m⟩
  rw [card_eq_zero.mp zero] at a
  exact notMem_empty _ a

theorem onlyZero (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (top : ∀ p, degree Q p ≤ 5) (t : count Q 3 = 11) (six : Six (tri Q))
    (z : number Q 0 = 1) (l : number Q 1 = 0) (w : number Q 2 = 5) (h : number Q 3 = 6) :
    Colorable Q := by
  obtain ⟨p,eq⟩ := card_eq_one.mp z
  have m : p ∈ univ.filter (fun x => degree Q x = 0) := by rw [eq]; simp
  refine Pad.zeroFive lin sz cap (mem_filter.mp m).2 ?_ top t w h six
  intro y ne
  have n : degree Q y ≠ 0 := by
    intro e
    have q : y ∈ univ.filter (fun x => degree Q x = 0) := mem_filter.mpr ⟨mem_univ _,e⟩
    rw [eq] at q
    exact ne (mem_singleton.mp q)
  have := noneOfCount l y
  omega

end Pent
end EFL13M33Three.Outside.Regular.Leaf
