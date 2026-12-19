module
public import EFL13.M33Three.TenPivotRoot04.Step16

@[expose] public section
namespace EFL13M33Three.TenPivotRoot04
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u15 : List Nat := [2564, 4612, 4736, 4864, 5124]
private def w15 : Moves := [(2564,3582863703552528),
(5124,2722152257434128)]
private def b15 : List Nat := [4736, 4864, 5124]
theorem solve15 (books : Books) : Sol 5 (decoded core) (decoded u15) := by
  apply table_step (p:=2564) (rows:=w15) (B:=b15) (V:=u16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=4) (b:=2564) (xs:=b15) (by decide +kernel) D n sub lin).elim
  · exact solve16 books
end EFL13M33Three.TenPivotRoot04
