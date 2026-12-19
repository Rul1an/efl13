module
public import EFL13.M33Three.TenPivotRoot02.Step20

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u19 : List Nat := [1156, 2308, 2564, 2688, 4356, 4612, 4736, 5376, 5632]
private def w19 : Moves := [(2564,3582863703552528),
(4356,2682583529042448)]
private def b19 : List Nat := [1156, 4356, 4736, 5376, 5632]
theorem solve19 (books : Books) : Sol 5 (decoded core) (decoded u19) := by
  apply table_step (p:=2564) (rows:=w19) (B:=b19) (V:=u20) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=2) (b:=2564) (xs:=b19) (by decide +kernel) D n sub lin).elim
  · exact solve20 books
end EFL13M33Three.TenPivotRoot02
