module
public import EFL13.M33Three.TenPivotRoot01.Step20

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u19 : List Nat := [56, 1092, 1156, 1284, 1540, 2072, 2088, 2096, 2116, 2180, 2308, 2564, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w19 : Moves := [(2072,3582863703552528),
(2088,3582863702569488),
(2096,3582863702446608)]
private def b19 : List Nat := [1092, 1156, 1284, 1540, 2116, 2180, 2308, 2564, 4108, 4116, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve19 (books : Books) : Sol 5 (decoded core) (decoded u19) := by
  apply table_step (p:=2072) (rows:=w19) (B:=b19) (V:=u20) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2072,b19) (by decide +kernel)
  · exact solve20 books
end EFL13M33Three.TenPivotRoot01
