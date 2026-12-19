module
public import EFL13.M33Three.TenPivotRoot01.Step08

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u7 : List Nat := [28, 44, 52, 56, 324, 388, 580, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1344, 1408, 1540, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2184, 2192, 2208, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w7 : Moves := [(2120,3582863703552528),
(2128,3582863703491088),
(2144,3582863701525008),
(2184,3582863451894288),
(2192,3582863451832848),
(2208,3582863449866768)]
private def b7 : List Nat := [28, 44, 52, 56, 324, 388, 580, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1344, 1408, 1540, 1600, 1664, 2068, 2084, 2096, 2180, 2192, 2208, 2308, 2320, 2336, 2432, 2564, 2576, 2592, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4176, 4192, 4228, 4232, 4240, 4256, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve7 (books : Books) : Sol 5 (decoded core) (decoded u7) := by
  apply table_step (p:=2120) (rows:=w7) (B:=b7) (V:=u8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2120,b7) (by decide +kernel)
  · exact solve8 books
end EFL13M33Three.TenPivotRoot01
