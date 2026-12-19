module
public import EFL13.M33Three.TenPivotRoot01.Step13

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u12 : List Nat := [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1344, 1408, 1540, 1600, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2368, 2432, 2564, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4416, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w12 : Moves := [(1344,3582863703552528),
(1408,3582863451894288),
(1600,3582799279043088),
(1664,3582799027384848)]
private def b12 : List Nat := [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1156, 1540, 1664, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2432, 2564, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5248, 5632]
theorem solve12 (books : Books) : Sol 5 (decoded core) (decoded u12) := by
  apply table_step (p:=1344) (rows:=w12) (B:=b12) (V:=u13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1344,b12) (by decide +kernel)
  · exact solve13 books
end EFL13M33Three.TenPivotRoot01
