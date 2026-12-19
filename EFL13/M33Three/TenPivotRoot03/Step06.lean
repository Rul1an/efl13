module
public import EFL13.M33Three.TenPivotRoot03.Step07

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u6 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 524, 532, 548, 580, 644, 772, 1036, 1044, 1060, 1092, 1156, 1284, 2060, 2068, 2084, 2116, 2180, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4108, 4116, 4132, 4164, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w6 : Moves := [(524,3582863703552528),
(532,3582863703491088),
(548,3582863701525008),
(580,3582863654339088),
(4108,2722152257434128),
(4116,2722152257372688),
(4132,2722152255406608),
(4164,2722152208220688)]
private def b6 : List Nat := [52, 56, 84, 88, 100, 104, 112, 1044, 1060, 1092, 1156, 1284, 2068, 2084, 2116, 2180, 2308, 2576, 2592, 2624, 2688, 2816, 4116, 4132, 4164, 4228, 4356, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve6 (books : Books) : Sol 5 (decoded core) (decoded u6) := by
  apply table_step (p:=524) (rows:=w6) (B:=b6) (V:=u7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (524,b6) (by decide +kernel)
  · exact solve7 books
end EFL13M33Three.TenPivotRoot03
