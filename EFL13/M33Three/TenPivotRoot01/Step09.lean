module
public import EFL13.M33Three.TenPivotRoot01.Step10

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u9 : List Nat := [28, 44, 52, 56, 324, 388, 580, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1344, 1408, 1540, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2368, 2432, 2564, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4356, 4360, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w9 : Moves := [(4168,3582863703552528),
(4176,3582863703491088),
(4192,3582863701525008),
(4232,3582863451894288),
(4240,3582863451832848),
(4256,3582863449866768)]
private def b9 : List Nat := [28, 44, 52, 56, 324, 388, 580, 644, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1344, 1408, 1540, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2368, 2432, 2564, 2624, 2688, 4116, 4132, 4144, 4228, 4240, 4256, 4356, 4368, 4384, 4480, 4612, 4624, 4640, 4736, 5124, 5136, 5152, 5248, 5376, 5632]
theorem solve9 (books : Books) : Sol 5 (decoded core) (decoded u9) := by
  apply table_step (p:=4168) (rows:=w9) (B:=b9) (V:=u10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (4168,b9) (by decide +kernel)
  · exact solve10 books
end EFL13M33Three.TenPivotRoot01
