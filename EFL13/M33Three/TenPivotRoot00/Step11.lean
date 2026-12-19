module
public import EFL13.M33Three.TenPivotRoot00.Step12

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u11 : List Nat := [28, 2564, 3076, 4612, 5124]
private def w11 : Moves := [(2564,3582863703552528),
(3076,3581832911401488),
(4612,3318980912886288),
(5124,3317950120735248)]
private def b11 : List Nat := [28, 5124]
theorem solve11 (books : Books) : Sol 5 (decoded core) (decoded u11) := by
  apply table_step (p:=2564) (rows:=w11) (B:=b11) (V:=u12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=0) (b:=2564) (xs:=b11) (by decide +kernel) D n sub lin).elim
  · exact solve12 books
end EFL13M33Three.TenPivotRoot00
