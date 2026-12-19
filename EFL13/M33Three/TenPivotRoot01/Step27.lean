module
public import EFL13.M33Three.TenPivotRoot01.Step28

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u27 : List Nat := [56, 4164, 4228, 4356, 4612, 5124, 5184, 5248, 5376, 5632]
private def w27 : Moves := [(4164,3582863703552528),
(4228,3582863451894288)]
private def b27 : List Nat := [56, 5248, 5376, 5632]
theorem solve27 (books : Books) : Sol 5 (decoded core) (decoded u27) := by
  apply table_step (p:=4164) (rows:=w27) (B:=b27) (V:=u28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=1) (b:=4164) (xs:=b27) (by decide +kernel) D n sub lin).elim
  · exact solve28 books
end EFL13M33Three.TenPivotRoot01
