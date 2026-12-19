module
public import EFL13.M33Three.TenPivotRoot01.Step21

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u20 : List Nat := [56, 1092, 1156, 1284, 1540, 2116, 2180, 2308, 2564, 4108, 4116, 4120, 4132, 4136, 4144, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w20 : Moves := [(4108,3582863703552528),
(4116,3582863703491088),
(4132,3582863701525008)]
private def b20 : List Nat := [56, 1092, 1156, 1284, 1540, 2116, 2180, 2308, 2564, 4144, 5136, 5152, 5184, 5248, 5376, 5632]
theorem solve20 (books : Books) : Sol 5 (decoded core) (decoded u20) := by
  apply table_step (p:=4108) (rows:=w20) (B:=b20) (V:=u21) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (4108,b20) (by decide +kernel)
  · exact solve21 books
end EFL13M33Three.TenPivotRoot01
