module
public import EFL13.M33Three.TenPivotRoot05.Step11

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u10 : List Nat := [1284, 1288, 1296, 1312, 1344, 1408, 2060, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w10 : Moves := [(1288,3582863703552528),
(1296,3582863703491088),
(1312,3582863701525008),
(1344,3582863654339088),
(1408,3582862647706128)]
private def b10 : List Nat := [2060, 2068, 2084, 2116, 2180, 2308, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5136, 5152, 5184, 5248]
theorem solve10 (books : Books) : Sol 5 (decoded core) (decoded u10) := by
  apply table_step (p:=1288) (rows:=w10) (B:=b10) (V:=u11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1288,b10) (by decide +kernel)
  · exact solve11 books
end EFL13M33Three.TenPivotRoot05
