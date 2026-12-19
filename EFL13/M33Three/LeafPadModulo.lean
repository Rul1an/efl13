module
public import EFL13.M33Three.LeafPadLower
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

variable {S : Family}
theorem sumCore (g : Dense Q S) :
    3 * S.card = 2 * (twos S).card + 3 * (univ.filter fun x => d S x = 3).card +
      4 * (univ.filter fun x => d S x = 4).card := by
  have total : ∑ x : P, d S x = 3 * S.card := by
    have eq : tri S = S := filter_true_of_mem (fun T h => (mem_filter.mp (g.sub h)).2)
    have h := incidence S univ
    have val (T) (ht : T ∈ S) : T.card = 3 := (mem_filter.mp (g.sub ht)).2
    simp only [univ_inter,degree,eq] at h
    rw [sum_congr rfl val,sum_const,smul_eq_mul] at h
    rw [Nat.mul_comm]
    exact h
  have eq (x : P) (_ : x ∈ univ) : d S x =
      2 * (if d S x = 2 then 1 else 0) + 3 * (if d S x = 3 then 1 else 0) +
      4 * (if d S x = 4 then 1 else 0) := by
    have := g.top x
    have := g.le x
    have n : d S x ≠ 1 := by
      intro h
      obtain ⟨T,m⟩ := card_pos.mp (show 0 < (atPt S x).card by change 0 < d S x; omega)
      obtain ⟨u,v⟩ := mem_filter.mp m
      have := (g.lowLink u v (by omega)).1
      omega
    split_ifs <;> omega
  rw [← total,sum_congr rfl eq,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← card_filter,← card_filter,← card_filter]
  rfl

theorem noTwo (g : Dense Q S) (t : count Q 3 = 11) (loss2 : loss Q ≤ 2) :
    (twos S).card = 0 := by
  by_contra! h
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨x,y,ne,dx,dy,_⟩ := double g (mem_filter.mp hz).2
  let F := univ.filter (fun v => d S v = 4)
  have incl : ({x,y} : Line) ⊆ F :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,dx⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,dy⟩))
  have sub : F ⊆ centres Q := fun _ h => mem_filter.mpr ⟨mem_univ _,g.four (mem_filter.mp h).2⟩
  have lim := twoMax g.sep t
  have n : ({x,y} : Line).card = 2 := by simp [ne]
  have eq := eq_of_subset_of_card_le (incl.trans sub) (by omega)
  have full (u) (du : degree Q u = 4) : u = x ∨ u = y := by
    have m : u ∈ centres Q := mem_filter.mpr ⟨mem_univ _,du⟩
    simpa [← eq] using m
  have sum := excess g.top t
  have le := card_le_card incl
  have := card_le_card sub
  have lo := lower g dx (by omega)
  have up := upper g full dx
  have e := sumCore g
  change 3 * S.card = 2 * (twos S).card + 3 * (univ.filter fun u => d S u = 3).card + 4 * F.card at e
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
