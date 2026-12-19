module
public import EFL13.M33Three.TenPivotRoot05.Step23

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u22 : List Nat := [4612, 5124, 5376]
private def w22 : Moves := [(4612,3582863703552528)]
private def b22 : List Nat := [5376]
theorem solve22 (books : Books) : Sol 5 (decoded core) (decoded u22) := by
  apply table_step (p:=4612) (rows:=w22) (B:=b22) (V:=u23) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=5) (b:=4612) (xs:=b22) (by decide +kernel) D n sub lin).elim
  · exact solve23 books
end EFL13M33Three.TenPivotRoot05
