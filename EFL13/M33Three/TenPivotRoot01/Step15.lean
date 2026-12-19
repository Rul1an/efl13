module
public import EFL13.M33Three.TenPivotRoot01.Step16

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u15 : List Nat := [28, 44, 52, 56, 1036, 1044, 1048, 1060, 1064, 1072, 1092, 1156, 1284, 1540, 2060, 2068, 2072, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w15 : Moves := [(28,3582863703552528),
(44,3582863702569488),
(52,3582863702446608)]
private def b15 : List Nat := [1060, 1064, 1072, 1092, 1156, 1284, 1540, 2084, 2088, 2096, 2116, 2180, 2308, 2564, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve15 (books : Books) : Sol 5 (decoded core) (decoded u15) := by
  apply table_step (p:=28) (rows:=w15) (B:=b15) (V:=u16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (28,b15) (by decide +kernel)
  · exact solve16 books
end EFL13M33Three.TenPivotRoot01
