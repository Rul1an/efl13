module
public import EFL13.M33Three.TenPivotRoot04.Step12

@[expose] public section
namespace EFL13M33Three.TenPivotRoot04
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u11 : List Nat := [644, 772, 1156, 1284, 2180, 2308, 2564, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376]
private def w11 : Moves := [(644,3582863703552528),
(772,3582859677020688),
(4228,2722152257434128),
(4356,2722148230902288)]
private def b11 : List Nat := [1284, 2308, 2816, 4356, 4616, 4624, 4640, 4672, 4864, 5124, 5248, 5376]
theorem solve11 (books : Books) : Sol 5 (decoded core) (decoded u11) := by
  apply table_step (p:=644) (rows:=w11) (B:=b11) (V:=u12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (644,b11) (by decide +kernel)
  · exact solve12 books
end EFL13M33Three.TenPivotRoot04
