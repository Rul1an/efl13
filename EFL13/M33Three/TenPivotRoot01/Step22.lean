module
public import EFL13.M33Three.TenPivotRoot01.Step23

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u22 : List Nat := [56, 1092, 1156, 1284, 1540, 2116, 2180, 2308, 2564, 4164, 4228, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632]
private def w22 : Moves := [(5128,3582863703552528),
(5136,3582863703491088),
(5152,3582863701525008)]
private def b22 : List Nat := [56, 1092, 1156, 1284, 1540, 2116, 2180, 2308, 2564, 4164, 4228, 4356, 4612]
theorem solve22 (books : Books) : Sol 5 (decoded core) (decoded u22) := by
  apply table_step (p:=5128) (rows:=w22) (B:=b22) (V:=u23) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (5128,b22) (by decide +kernel)
  · exact solve23 books
end EFL13M33Three.TenPivotRoot01
