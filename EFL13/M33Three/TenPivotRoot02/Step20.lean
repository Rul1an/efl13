module
public import EFL13.M33Three.TenPivotRoot02.Step21

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u20 : List Nat := [1156, 2308, 2688, 4612, 4736, 5376, 5632]
private def w20 : Moves := [(2688,3582863703552528),
(5376,2682583529042448)]
private def b20 : List Nat := [1156, 2308, 4612, 5376, 5632]
theorem solve20 (books : Books) : Sol 5 (decoded core) (decoded u20) := by
  apply table_step (p:=2688) (rows:=w20) (B:=b20) (V:=u21) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact books (2688,b20) (by decide +kernel)
  · exact solve21 books
end EFL13M33Three.TenPivotRoot02
