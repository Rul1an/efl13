module
public import EFL13.M33Three.TenPivotRoot01.Step14

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u13 : List Nat := [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2368, 2432, 2564, 2624, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4416, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w13 : Moves := [(2368,3582863703552528),
(2432,3582863451894288),
(2624,3582799279043088),
(2688,3582799027384848)]
private def b13 : List Nat := [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2180, 2564, 2688, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve13 (books : Books) : Sol 5 (decoded core) (decoded u13) := by
  apply table_step (p:=2368) (rows:=w13) (B:=b13) (V:=u14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2368,b13) (by decide +kernel)
  · exact solve14 books
end EFL13M33Three.TenPivotRoot01
