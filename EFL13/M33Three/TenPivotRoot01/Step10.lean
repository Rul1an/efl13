module
public import EFL13.M33Three.TenPivotRoot01.Step11

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u10 : List Nat := [28, 44, 52, 56, 324, 388, 580, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1344, 1408, 1540, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2368, 2432, 2564, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w10 : Moves := [(4360,3582863703552528),
(4368,3582863703491088),
(4384,3582863701525008),
(4616,3582799279043088),
(4624,3582799278981648),
(4640,3582799277015568)]
private def b10 : List Nat := [28, 44, 52, 56, 324, 388, 580, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1344, 1408, 1540, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2368, 2432, 2564, 2624, 2688, 4116, 4132, 4144, 4164, 4228, 4612, 4624, 4640, 4672, 4736, 5124, 5136, 5152, 5184, 5248, 5632]
theorem solve10 (books : Books) : Sol 5 (decoded core) (decoded u10) := by
  apply table_step (p:=4360) (rows:=w10) (B:=b10) (V:=u11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (4360,b10) (by decide +kernel)
  · exact solve11 books
end EFL13M33Three.TenPivotRoot01
