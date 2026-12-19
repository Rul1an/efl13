module
public import EFL13.M33Three.QuadNineTwin567Use
public import EFL13.M33Three.QuadNineTwin056Use
public import EFL13.M33Three.QuadNineTwin135Use
public import EFL13.M33Three.QuadNineTwin156Use
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
open Stripe3.Two.Next
set_option maxHeartbeats 4800000
theorem pairedThree : ∀ G ∈ types3, Supply4433 (model G) := by
  intro G h
  simp only [types3,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact X056.paired
  · exact X135.paired
  · exact X156.paired
  · exact X567.paired

variable {F : Family} {L : Line}
theorem Quad.onlyShortThree (S : Quad F L) (total : count F 3 = 17) (n : (outer F L).card = 3)
    (small : ∀ P : Order4 F L, SmallEnd P → Colorable F) : Colorable F :=
  S.seventeenThree total n pairedThree small

theorem Quad.largeThree (S : Quad F L) (total : count F 3 = 17) (n : (outer F L).card = 3)
    (large : ∀ a ∈ L, 3 ≤ r F L a) : Colorable F := by
  apply S.onlyShortThree total n
  intro P small
  have two := small 3
  rw [P.size S,ite_eq_left rfl] at two
  have := large _ (P.anchor 3).property
  omega
end EFL13M33Three.QuadNine
