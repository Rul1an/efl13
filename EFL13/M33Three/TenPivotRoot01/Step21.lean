module
public import EFL13.M33Three.TenPivotRoot01.Step22

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u21 : List Nat := [56, 1092, 1156, 1284, 1540, 2116, 2180, 2308, 2564, 4120, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w21 : Moves := [(4120,3582863703552528),
(4136,3582863702569488),
(4144,3582863702446608)]
private def b21 : List Nat := [1092, 1156, 1284, 1540, 2116, 2180, 2308, 2564, 4164, 4228, 4356, 4612, 5124, 5152, 5184, 5248, 5376, 5632]
theorem solve21 (books : Books) : Sol 5 (decoded core) (decoded u21) := by
  apply table_step (p:=4120) (rows:=w21) (B:=b21) (V:=u22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (4120,b21) (by decide +kernel)
  · exact solve22 books
end EFL13M33Three.TenPivotRoot01
