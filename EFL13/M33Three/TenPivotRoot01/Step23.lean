module
public import EFL13.M33Three.TenPivotRoot01.Step24

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u23 : List Nat := [56, 1092, 1156, 1284, 1540, 2116, 2180, 2308, 2564, 4164, 4228, 4356, 4612, 5124, 5184, 5248, 5376, 5632]
private def w23 : Moves := [(1092,3582863703552528),
(1156,3582863451894288)]
private def b23 : List Nat := [56, 2180, 2308, 2564, 4228, 4356, 4612, 5248, 5376, 5632]
theorem solve23 (books : Books) : Sol 5 (decoded core) (decoded u23) := by
  apply table_step (p:=1092) (rows:=w23) (B:=b23) (V:=u24) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1092,b23) (by decide +kernel)
  · exact solve24 books
end EFL13M33Three.TenPivotRoot01
