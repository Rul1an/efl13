module
public import EFL13.M33Three.TenPivotRoot05.Step18

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u17 : List Nat := [1284, 2308, 2564, 4356, 4612, 5124, 5128, 5136, 5152, 5184, 5248, 5376]
private def w17 : Moves := [(5128,3582863703552528),
(5136,3582863703491088),
(5152,3582863701525008),
(5184,3582863654339088),
(5248,3582862647706128)]
private def b17 : List Nat := [1284, 2308, 2564, 4356, 4612]
theorem solve17 (books : Books) : Sol 5 (decoded core) (decoded u17) := by
  apply table_step (p:=5128) (rows:=w17) (B:=b17) (V:=u18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=5) (b:=5128) (xs:=b17) (by decide +kernel) D n sub lin).elim
  · exact solve18 books
end EFL13M33Three.TenPivotRoot05
