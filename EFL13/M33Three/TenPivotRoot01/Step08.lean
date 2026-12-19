module
public import EFL13.M33Three.TenPivotRoot01.Step09

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u8 : List Nat := [28, 44, 52, 56, 324, 388, 580, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1344, 1408, 1540, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w8 : Moves := [(2312,3582863703552528),
(2320,3582863703491088),
(2336,3582863701525008),
(2568,3582799279043088),
(2576,3582799278981648),
(2592,3582799277015568)]
private def b8 : List Nat := [28, 44, 52, 56, 324, 388, 580, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1344, 1408, 1540, 1600, 1664, 2068, 2084, 2096, 2116, 2180, 2564, 2576, 2592, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4356, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve8 (books : Books) : Sol 5 (decoded core) (decoded u8) := by
  apply table_step (p:=2312) (rows:=w8) (B:=b8) (V:=u9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2312,b8) (by decide +kernel)
  · exact solve9 books
end EFL13M33Three.TenPivotRoot01
