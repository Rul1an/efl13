module
public import EFL13.M33Three.TenPivotRoot03.Step15

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u14 : List Nat := [2564, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124]
private def w14 : Moves := [(4616,3582863703552528),
(4624,3582863703491088),
(4640,3582863701525008),
(4672,3582863654339088)]
private def b14 : List Nat := [2564, 5124]
theorem solve14 (books : Books) : Sol 5 (decoded core) (decoded u14) := by
  apply table_step (p:=4616) (rows:=w14) (B:=b14) (V:=u15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=3) (b:=4616) (xs:=b14) (by decide +kernel) D n sub lin).elim
  · exact solve15 books
end EFL13M33Three.TenPivotRoot03
