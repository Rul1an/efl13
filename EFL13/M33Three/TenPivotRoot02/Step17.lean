module
public import EFL13.M33Three.TenPivotRoot02.Step18

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u17 : List Nat := [1156, 1540, 1664, 2308, 2564, 2688, 4228, 4356, 4612, 4736, 5248, 5376, 5632]
private def w17 : Moves := [(1540,3582863703552528),
(4228,2682583529042448)]
private def b17 : List Nat := [2308, 2688, 4228, 4356, 4736, 5248, 5376]
theorem solve17 (books : Books) : Sol 5 (decoded core) (decoded u17) := by
  apply table_step (p:=1540) (rows:=w17) (B:=b17) (V:=u18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (1540,b17) (by decide +kernel)
  · exact solve18 books
end EFL13M33Three.TenPivotRoot02
