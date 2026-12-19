module
public import EFL13.M33Three.QuadNineFieldEnd
public import EFL13.M33Three.QuadNineTenEnd
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem Quad.atTen (S : Quad F L) (fail : ¬Colorable F)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (mass : (Anc F L).card = 10) :
    ∃ T : Order4 F L, T.form = (4,2,2,2) := by
  obtain ⟨T,eq|⟨shape,three⟩⟩ := (S.tenDirect dis mass).resolve_left fail
  · exact ⟨T,eq⟩
  exact (fail (T.sixActive S dis shape three)).elim

theorem Quad.thirteenForm (S : Quad F L) (fail : ¬Colorable F)
    (disjoint : ¬Crossing F L) (n : count F 3 = 13) :
    (outer F L).card = 3 ∧ (outer F L).biUnion id = outside L ∧
     ∃ T : Order4 F L, T.form = (4,2,2,2) := by
  obtain ⟨k,eq,_⟩ := S.atThirteen fail disjoint n
  have dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N := by
    intro M m N t ne
    by_contra clash
    exact disjoint ⟨M,m,N,t,ne,clash⟩
  rw [S.tally] at n
  exact ⟨k,eq,S.atTen fail dis (by omega)⟩
end EFL13M33Three.QuadNine
