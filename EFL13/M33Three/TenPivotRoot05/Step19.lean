module
public import EFL13.M33Three.TenPivotRoot05.Step20

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u19 : List Nat := [2308, 2564, 4356, 4612, 5124, 5376]
private def w19 : Moves := [(2308,3582863703552528)]
private def b19 : List Nat := [4612, 5124, 5376]
theorem solve19 (books : Books) : Sol 5 (decoded core) (decoded u19) := by
  apply table_step (p:=2308) (rows:=w19) (B:=b19) (V:=u20) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=5) (b:=2308) (xs:=b19) (by decide +kernel) D n sub lin).elim
  · exact solve20 books
end EFL13M33Three.TenPivotRoot05
