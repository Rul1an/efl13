module
public import EFL13.M33Three.TenPivotRoot05.Step24

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u23 : List Nat := [5124, 5376]
private def w23 : Moves := [(5124,3582863703552528)]
private def b23 : List Nat := []
theorem solve23 (books : Books) : Sol 5 (decoded core) (decoded u23) := by
  apply table_step (p:=5124) (rows:=w23) (B:=b23) (V:=u24) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=5) (b:=5124) (xs:=b23) (by decide +kernel) D n sub lin).elim
  · exact solve24 books
end EFL13M33Three.TenPivotRoot05
