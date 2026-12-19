module
public import EFL13.M33Three.TenPivotRoot03.Step08

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u7 : List Nat := [28, 44, 52, 56, 76, 84, 88, 100, 104, 112, 644, 772, 1036, 1044, 1060, 1092, 1156, 1284, 2060, 2068, 2084, 2116, 2180, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w7 : Moves := [(1036,3582863703552528),
(1044,3582863703491088),
(1060,3582863701525008),
(1092,3582863654339088),
(2060,2722152257434128),
(2068,2722152257372688),
(2084,2722152255406608),
(2116,2722152208220688)]
private def b7 : List Nat := [52, 56, 84, 88, 100, 104, 112, 644, 772, 2068, 2084, 2116, 2180, 2308, 2564, 2568, 2576, 2592, 2624, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5136, 5152, 5184, 5248, 5376]
theorem solve7 (books : Books) : Sol 5 (decoded core) (decoded u7) := by
  apply table_step (p:=1036) (rows:=w7) (B:=b7) (V:=u8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1036,b7) (by decide +kernel)
  · exact solve8 books
end EFL13M33Three.TenPivotRoot03
