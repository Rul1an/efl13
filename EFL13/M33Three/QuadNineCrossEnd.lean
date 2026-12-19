module
public import EFL13.M33Three.QuadNineCrossMix
public import EFL13.M33Three.QuadNineSaturated
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

theorem Quad.doubleOnly (S : Quad F L) (few : (outer F L).card ≤ 2)
    {z : Point} (hz : 2 ≤ deg (outer F L) z) :
    ∀ x, deg (outer F L) x ≤ 1 ∨ (x = z ∧ deg (outer F L) x = 2) := by
  obtain ⟨A,i,B,j,d⟩ := one_lt_card.mp (show 1 < (thru (outer F L) z).card from hz)
  obtain ⟨a,za⟩ := mem_thru.mp i
  obtain ⟨b,zb⟩ := mem_thru.mp j
  have ab := S.g.linear A (mem_filter.mp (mem_filter.mp a).1).1 B (mem_filter.mp (mem_filter.mp b).1).1 d
  intro x
  by_cases lo : deg (outer F L) x ≤ 1
  · exact Or.inl lo
  have hi : 2 ≤ deg (outer F L) x := by omega
  have sub : thru (outer F L) x ⊆ outer F L := fun _ m => (mem_thru.mp m).1
  have eq := eq_of_subset_of_card_le sub (few.trans hi)
  have both : x ∈ A ∩ B := mem_inter.mpr
    ⟨(mem_thru.mp (eq.symm ▸ a : A ∈ thru (outer F L) x)).2,
     (mem_thru.mp (eq.symm ▸ b : B ∈ thru (outer F L) x)).2⟩
  exact Or.inr ⟨card_le_one.mp ab x both z (mem_inter.mpr ⟨za,zb⟩),
    le_antisymm ((card_le_card sub).trans few) hi⟩


theorem Quad.emptyPivot (S : Quad F L) (fail : ¬Colorable F)
    (many : 14 ≤ count F 3) (few : (outer F L).card ≤ 2) :
    (outer F L).card = 2 ∧ (saturated F L).card ≤ 2 ∧
      ∃ z ∈ outside L, deg (outer F L) z = 2 ∧ deg (Anc F L) z = 0 := by
  obtain ⟨n,z,hz,two,low⟩ := S.twoResidual fail many few
  have cap := S.anchoredLimit
  have small : (saturated F L).card ≤ 2 := by
    by_contra! h
    exact fail (S.saturatedThree (by omega) (by omega) h)
  refine ⟨n,small,z,hz,two,?_⟩
  by_contra ne
  rw [S.tally] at many
  exact fail (S.markedDouble (S.doubleOnly few two.ge) two (by omega) small (by omega))

end EFL13M33Three.QuadNine
