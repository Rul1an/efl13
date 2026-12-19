module
public import EFL13.M33Three.TenPivotRoot05.Step19

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u18 : List Nat := [1284, 2308, 2564, 4356, 4612, 5124, 5376]
private def w18 : Moves := [(1284,3582863703552528)]
private def b18 : List Nat := [2564, 4612]
theorem solve18 (books : Books) : Sol 5 (decoded core) (decoded u18) := by
  apply table_step (p:=1284) (rows:=w18) (B:=b18) (V:=u19) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=5) (b:=1284) (xs:=b18) (by decide +kernel) D n sub lin).elim
  · exact solve19 books
end EFL13M33Three.TenPivotRoot05
