module
public import EFL13.M33Three.LeafPadDouble
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

variable {S : Family}
theorem excess (top : ∀ x, degree Q x ≤ 4) (t : count Q 3 = 11) :
    (high Q).card + 2 * (centres Q).card = 7 + loss Q := by
  have total : ∑ x : P, degree Q x = 33 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 11 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have eq (x : P) (_ : x ∈ univ) : degree Q x + (2 - degree Q x) =
      2 + (if degree Q x = 3 then 1 else 0) + 2 * (if degree Q x = 4 then 1 else 0) := by
    have := top x
    split_ifs <;> omega
  have more := sum_congr (s₁:=univ) rfl eq
  rw [sum_add_distrib,total,sum_add_distrib,sum_add_distrib,← mul_sum,
      sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at more
  rw [← card_filter,← card_filter] at more
  change 33 + loss Q = 13 * 2 + (high Q).card + 2 * (centres Q).card at more
  omega

theorem lower (g : Dense Q S) (dp : d S p = 4) (few : (high Q).card ≤ 5) :
    3 ≤ (twos S).card := by
  have linS : Linear S := fun T ht V hv =>
    g.lin T (mem_filter.mp (g.sub ht)).1 V (mem_filter.mp (g.sub hv)).1
  have eq : tri S = S := filter_true_of_mem (fun T h => (mem_filter.mp (g.sub h)).2)
  have size := support_size linS p (by unfold degree; rw [eq]; exact (by omega : 0 < d S p))
  have sub : support S p ⊆ insert p (high Q ∪ twos S) := by
    intro x hx
    by_cases ne : x = p
    · exact mem_insert.mpr (.inl ne)
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx
    obtain ⟨m,pt⟩ := mem_filter.mp ht
    change T ∈ tri S at m
    rw [eq] at m
    have a := g.sep T (g.sub m) p pt (g.four dp) x xt ne
    have b := g.le x
    simp only [high,twos,mem_insert,mem_union,mem_filter,mem_univ,true_and]
    by_cases low : d S x ≤ 2
    · have := (g.lowLink m xt low).1
      omega
    omega
  have le := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le (high Q) (twos S)
  have n : degree S p = 4 := by unfold degree; rw [eq]; exact dp
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
