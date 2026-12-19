module
public import EFL13.M33Three.TenPivotRoot05.Step10

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u9 : List Nat := [1036, 1044, 1060, 1092, 1156, 1284, 1288, 1296, 1312, 1344, 1408, 2060, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w9 : Moves := [(1036,3582863703552528),
(1044,3582863703491088),
(1060,3582863701525008),
(1092,3582863654339088),
(1156,3582862647706128)]
private def b9 : List Nat := [1296, 1312, 1344, 1408, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5136, 5152, 5184, 5248, 5376]
theorem solve9 (books : Books) : Sol 5 (decoded core) (decoded u9) := by
  apply table_step (p:=1036) (rows:=w9) (B:=b9) (V:=u10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1036,b9) (by decide +kernel)
  · exact solve10 books
end EFL13M33Three.TenPivotRoot05
