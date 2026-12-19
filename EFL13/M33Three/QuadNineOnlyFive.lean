module
public import EFL13.M33Three.QuadNineFourteenSplit
public import EFL13.M33Three.QuadNineLayer6
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2400000
variable {F : Family} {L : Line}

theorem Quad.onlyFive (S : Quad F L) (total : count F 3 = 19)
    (fail : ¬Colorable F) : (outer F L).card = 5 ∧ (Anc F L).card = 14 ∧ Crossing F L ∧
    (LowAnchor F L ∨ Hub F L) ∧ (∀ P : Order4 F L, SmallEnd P ∨ EvenEnd P) := by
  obtain ⟨cases',_,_,cr,ln⟩ := S.residualRows (by omega) (by omega) fail
  have ds : (outer F L).card ≠ 6 := fun h => fail (S.layer6 total h)
  have five : (outer F L).card = 5 := by omega
  have := S.tally
  exact ⟨five,by omega,cr,ln,S.fourteenAnchored (by omega)⟩

theorem Quad.reduce35 (S : Quad F L) (total : count F 3 = 19)
    (five : (outer F L).card = 5 → (Anc F L).card = 14 → Crossing F L →
      (LowAnchor F L ∨ Hub F L) → Colorable F) : Colorable F := by
  by_contra fail
  obtain ⟨s,t,c,d,_⟩ := S.onlyFive total fail
  exact fail (five s t c d)
end EFL13M33Three.QuadNine
