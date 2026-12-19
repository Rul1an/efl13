module
public import EFL13.M33Three.TenPivotRoot05.Step17

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u16 : List Nat := [1284, 2308, 2564, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w16 : Moves := [(4616,3582863703552528),
(4624,3582863703491088),
(4640,3582863701525008),
(4672,3582863654339088),
(4736,3582862647706128)]
private def b16 : List Nat := [1284, 2308, 2564, 4356, 5124, 5136, 5152, 5184, 5248, 5376]
theorem solve16 (books : Books) : Sol 5 (decoded core) (decoded u16) := by
  apply table_step (p:=4616) (rows:=w16) (B:=b16) (V:=u17) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=5) (b:=4616) (xs:=b16) (by decide +kernel) D n sub lin).elim
  · exact solve17 books
end EFL13M33Three.TenPivotRoot05
