module
public import EFL13.M33Three.TenPivotRoot05.Step21

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u20 : List Nat := [2564, 4356, 4612, 5124, 5376]
private def w20 : Moves := [(2564,3582863703552528)]
private def b20 : List Nat := [4356, 5124, 5376]
theorem solve20 (books : Books) : Sol 5 (decoded core) (decoded u20) := by
  apply table_step (p:=2564) (rows:=w20) (B:=b20) (V:=u21) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=5) (b:=2564) (xs:=b20) (by decide +kernel) D n sub lin).elim
  · exact solve21 books
end EFL13M33Three.TenPivotRoot05
