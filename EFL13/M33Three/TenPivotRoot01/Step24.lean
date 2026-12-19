module
public import EFL13.M33Three.TenPivotRoot01.Step25

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u24 : List Nat := [56, 1284, 1540, 2116, 2180, 2308, 2564, 4164, 4228, 4356, 4612, 5124, 5184, 5248, 5376, 5632]
private def w24 : Moves := [(1284,3582863703552528),
(1540,3582799279043088)]
private def b24 : List Nat := [56, 2116, 2180, 2564, 4164, 4228, 4612, 5184, 5248, 5632]
theorem solve24 (books : Books) : Sol 5 (decoded core) (decoded u24) := by
  apply table_step (p:=1284) (rows:=w24) (B:=b24) (V:=u25) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1284,b24) (by decide +kernel)
  · exact solve25 books
end EFL13M33Three.TenPivotRoot01
