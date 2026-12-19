module
public import EFL13.M33Three.QuadNineForkFinish
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family count)
open Cells
variable {F : Family} {L : Line}
theorem Quad.shortEnd (S : Quad F L) (n : (outer F L).card = 3)
    (P : Order4 F L) (l : SmallEnd P) : Colorable F := by
  obtain ⟨B⟩ := Fork.Setup.make S P l n
  exact B.complete

theorem Quad.threeFromTables (S : Quad F L) (total : count F 3 = 17)
    (n : (outer F L).card = 3) (tables : ∀ G ∈ types3, Supply4433 (model G)) :
    Colorable F := S.seventeenThree total n tables (S.shortEnd n)

end EFL13M33Three.QuadNine
