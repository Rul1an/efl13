module
public import EFL13.M33Three.TenPivotRoot02.Step16

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u15 : List Nat := [644, 1156, 1284, 1540, 1664, 2180, 2308, 2564, 2688, 4228, 4356, 4612, 4736, 5124, 5248, 5376, 5632]
private def w15 : Moves := [(644,3582863703552528),
(5124,2682583529042448)]
private def b15 : List Nat := [1284, 2308, 4356, 5124, 5248, 5376, 5632]
theorem solve15 (books : Books) : Sol 5 (decoded core) (decoded u15) := by
  apply table_step (p:=644) (rows:=w15) (B:=b15) (V:=u16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=2) (b:=644) (xs:=b15) (by decide +kernel) D n sub lin).elim
  · exact solve16 books
end EFL13M33Three.TenPivotRoot02
