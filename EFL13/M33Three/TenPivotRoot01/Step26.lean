module
public import EFL13.M33Three.TenPivotRoot01.Step27

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u26 : List Nat := [56, 2308, 2564, 4164, 4228, 4356, 4612, 5124, 5184, 5248, 5376, 5632]
private def w26 : Moves := [(2308,3582863703552528),
(2564,3582799279043088)]
private def b26 : List Nat := [56, 4164, 4228, 4612, 5124, 5184, 5248, 5376, 5632]
theorem solve26 (books : Books) : Sol 5 (decoded core) (decoded u26) := by
  apply table_step (p:=2308) (rows:=w26) (B:=b26) (V:=u27) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=1) (b:=2308) (xs:=b26) (by decide +kernel) D n sub lin).elim
  · exact solve27 books
end EFL13M33Three.TenPivotRoot01
