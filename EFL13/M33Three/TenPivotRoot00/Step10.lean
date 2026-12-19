module
public import EFL13.M33Three.TenPivotRoot00.Step11

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u10 : List Nat := [28, 536, 1048, 2072, 2564, 3076, 4120, 4612, 5124]
private def w10 : Moves := [(536,3582863703552528),
(1048,3581832911401488),
(2072,2987065840251408),
(4120,2723183049585168)]
private def b10 : List Nat := [2564, 3076, 4612, 5124]
theorem solve10 (books : Books) : Sol 5 (decoded core) (decoded u10) := by
  apply table_step (p:=536) (rows:=w10) (B:=b10) (V:=u11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=0) (b:=536) (xs:=b10) (by decide +kernel) D n sub lin).elim
  · exact solve11 books
end EFL13M33Three.TenPivotRoot00
