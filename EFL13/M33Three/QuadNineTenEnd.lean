module
public import EFL13.M33Three.QuadNineFourteenMix
public import EFL13.M33Three.QuadNineTwinReady
public import EFL13.M33Three.QuadNineTwinSplit
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem Quad.tenDirect (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (mass : (Anc F L).card = 10) : Colorable F ∨ TwinRest F L :=
  S.tenSplit twinRoots pinRoots dis mass

theorem Quad.atThirteen (S : Quad F L) (fail : ¬Colorable F)
    (disjoint : ¬Crossing F L) (n : count F 3 = 13) :
    (outer F L).card = 3 ∧ (outer F L).biUnion id = outside L ∧ TwinRest F L := by
  have dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N := by
    intro M m N n ne
    by_contra clash
    exact disjoint ⟨M,m,N,n,ne,clash⟩
  have off : (↑(outer F L) : Set Line).PairwiseDisjoint id :=
    fun M m N n => dis M m N n
  have sub : (outer F L).biUnion id ⊆ outside L := by
    intro x h
    obtain ⟨M,m,k⟩ := mem_biUnion.mp h
    exact exteriorSub m k
  have eq : ((outer F L).biUnion id).card = (outer F L).card * 3 := by
    rw [card_biUnion off]
    have total : (∑ M ∈ outer F L, (id M).card) = ∑ _M ∈ outer F L, 3 :=
      sum_congr rfl fun _ m => (mem_filter.mp m).2
    rw [total,sum_const,smul_eq_mul]
  have bound := card_le_card sub
  have nine := S.nine
  have h := (S.separatedLimit fail disjoint).2
  rw [S.tally] at n
  exact ⟨by omega,eq_of_subset_of_card_le sub (by omega),(S.tenDirect dis (by omega)).resolve_left fail⟩
end EFL13M33Three.QuadNine
