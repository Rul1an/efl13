module
public import EFL13.M33Three.TenPivotRoot01.Step32

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u31 : List Nat := [56, 5124]
private def w31 : Moves := [(56,3582863703552528)]
private def b31 : List Nat := [5124]
theorem solve31 (books : Books) : Sol 5 (decoded core) (decoded u31) := by
  apply table_step (p:=56) (rows:=w31) (B:=b31) (V:=u32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=1) (b:=56) (xs:=b31) (by decide +kernel) D n sub lin).elim
  · exact solve32 books
end EFL13M33Three.TenPivotRoot01
