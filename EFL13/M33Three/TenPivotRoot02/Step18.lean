module
public import EFL13.M33Three.TenPivotRoot02.Step19

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u18 : List Nat := [1156, 1664, 2308, 2564, 2688, 4356, 4612, 4736, 5248, 5376, 5632]
private def w18 : Moves := [(1664,3582863703552528),
(5248,2682583529042448)]
private def b18 : List Nat := [2308, 2564, 4356, 4612, 5376]
theorem solve18 (books : Books) : Sol 5 (decoded core) (decoded u18) := by
  apply table_step (p:=1664) (rows:=w18) (B:=b18) (V:=u19) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=2) (b:=1664) (xs:=b18) (by decide +kernel) D n sub lin).elim
  · exact solve19 books
end EFL13M33Three.TenPivotRoot02
