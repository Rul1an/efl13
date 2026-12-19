module
public import EFL13.M33Three.TenPivotRoot05.Step22

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u21 : List Nat := [4356, 4612, 5124, 5376]
private def w21 : Moves := [(4356,3582863703552528)]
private def b21 : List Nat := []
theorem solve21 (books : Books) : Sol 5 (decoded core) (decoded u21) := by
  apply table_step (p:=4356) (rows:=w21) (B:=b21) (V:=u22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=5) (b:=4356) (xs:=b21) (by decide +kernel) D n sub lin).elim
  · exact solve22 books
end EFL13M33Three.TenPivotRoot05
