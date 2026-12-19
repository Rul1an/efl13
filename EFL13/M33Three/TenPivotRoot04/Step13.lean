module
public import EFL13.M33Three.TenPivotRoot04.Step14

@[expose] public section
namespace EFL13M33Three.TenPivotRoot04
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u13 : List Nat := [2564, 2688, 2816, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376]
private def w13 : Moves := [(2688,3582863703552528),
(2816,3582859677020688),
(5248,2722152257434128),
(5376,2722148230902288)]
private def b13 : List Nat := [4612, 4616, 4624, 4640, 4672, 4864, 5124, 5248, 5376]
theorem solve13 (books : Books) : Sol 5 (decoded core) (decoded u13) := by
  apply table_step (p:=2688) (rows:=w13) (B:=b13) (V:=u14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=4) (b:=2688) (xs:=b13) (by decide +kernel) D n sub lin).elim
  · exact solve14 books
end EFL13M33Three.TenPivotRoot04
