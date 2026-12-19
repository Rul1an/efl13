module
public import EFL13.M33Three.TenPivotRoot03.Step13

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u12 : List Nat := [1156, 1284, 2180, 2308, 2564, 2688, 2816, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376]
private def w12 : Moves := [(1156,3582863703552528),
(1284,3582859677020688),
(2180,2722152257434128),
(2308,2722148230902288)]
private def b12 : List Nat := [2308, 2564, 2688, 2816, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5376]
theorem solve12 (books : Books) : Sol 5 (decoded core) (decoded u12) := by
  apply table_step (p:=1156) (rows:=w12) (B:=b12) (V:=u13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1156,b12) (by decide +kernel)
  · exact solve13 books
end EFL13M33Three.TenPivotRoot03
