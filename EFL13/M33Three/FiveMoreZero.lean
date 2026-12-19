module
public import EFL13.M33Three.FiveMorePaint
public import EFL13.Rank5Local.K8GeometricResult

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open Finset EFL13Geometry EFL13Completion
variable {F : Family} {L : Line}
set_option maxHeartbeats 1500000

theorem cost (S : Sparse F L) : F.card + 2 * count F 3 + 9 = 78 := by
  classical
  have eq : ∑ M ∈ F, ((1 : ℕ) + (if M.card = 3 then 2 else 0) +
      (if M = L then 9 else 0)) = 78 := by
    rw [← pair_count F S.g.linear S.g.complete]
    apply sum_congr rfl
    intro M h
    by_cases ne : M = L
    · subst M
      rw [S.five,ite_eq_left rfl]
      decide
    have le := S.cap M h ne
    have lo := S.g.size M h
    rw [ite_eq_right ne]
    rcases (by omega : M.card = 2 ∨ M.card = 3) with e|e <;> rw [e] <;> decide
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at eq
  have u : F.filter (fun M => M = L) = {L} := by
    ext x
    rw [mem_filter,mem_singleton]
    exact ⟨And.right,fun e => ⟨e.symm ▸ S.hl,e⟩⟩
  rw [u] at eq
  simp only [sum_const,card_singleton,smul_eq_mul,Nat.mul_one,Nat.one_mul] at eq
  unfold count
  rw [Nat.mul_comm 2]
  exact eq

theorem zero (S : Sparse F L) (many : 8 ≤ count F 3)
    (none : (outer F L).card = 0) : Colorable F := by
  have bound := cost S
  apply EFLK8Complete.geometric S.g S.hl S.five _ (by omega)
  rw [← outEq] at none
  intro M hm
  have two := LL.two_sdiff S.g hm
  have ne : M ≠ L := by rintro rfl; simp at two
  have fm : M ∈ F := (mem_union.mp hm).elim (fun h => (mem_filter.mp h).1)
        (fun h => (mem_filter.mp h).1)
  have sz := card_sdiff_add_card_inter M L
  have lim := S.cap M fm ne
  by_contra e
  have occ : (FiveFree.exterior F L).Nonempty := ⟨M,mem_filter.mpr
    ⟨fm,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩⟩
  exact (card_pos.mpr occ).ne' none

end EFL13M33Three.Vacancy.Flex.More
