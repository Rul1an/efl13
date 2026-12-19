module
public import EFL13.M33Three.TenPivotRoot01.Step15

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u14 : List Nat := [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4416, 4480, 4612, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w14 : Moves := [(4416,3582863703552528),
(4480,3582863451894288),
(4672,3582799279043088),
(4736,3582799027384848)]
private def b14 : List Nat := [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4120, 4132, 4136, 4144, 4228, 4612, 4736, 5124, 5128, 5136, 5152, 5248, 5632]
theorem solve14 (books : Books) : Sol 5 (decoded core) (decoded u14) := by
  apply table_step (p:=4416) (rows:=w14) (B:=b14) (V:=u15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (4416,b14) (by decide +kernel)
  · exact solve15 books
end EFL13M33Three.TenPivotRoot01
