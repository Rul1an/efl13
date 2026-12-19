module
public import EFL13.M33Three.TenPivotRoot05.Step08

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u7 : List Nat := [268, 276, 292, 324, 388, 524, 532, 548, 580, 644, 1036, 1044, 1060, 1092, 1156, 1284, 1288, 1296, 1312, 1344, 1408, 2060, 2068, 2084, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w7 : Moves := [(268,3582863703552528),
(276,3582863703491088),
(292,3582863701525008),
(324,3582863654339088),
(388,3582862647706128)]
private def b7 : List Nat := [532, 548, 580, 644, 1044, 1060, 1092, 1156, 1296, 1312, 1344, 1408, 2068, 2084, 2116, 2180, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4116, 4132, 4164, 4228, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
theorem solve7 (books : Books) : Sol 5 (decoded core) (decoded u7) := by
  apply table_step (p:=268) (rows:=w7) (B:=b7) (V:=u8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (268,b7) (by decide +kernel)
  · exact solve8 books
end EFL13M33Three.TenPivotRoot05
