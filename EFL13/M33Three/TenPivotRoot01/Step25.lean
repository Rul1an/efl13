module
public import EFL13.M33Three.TenPivotRoot01.Step26

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u25 : List Nat := [56, 2116, 2180, 2308, 2564, 4164, 4228, 4356, 4612, 5124, 5184, 5248, 5376, 5632]
private def w25 : Moves := [(2116,3582863703552528),
(2180,3582863451894288)]
private def b25 : List Nat := [56, 4228, 4356, 4612, 5124, 5184, 5248, 5376, 5632]
theorem solve25 (books : Books) : Sol 5 (decoded core) (decoded u25) := by
  apply table_step (p:=2116) (rows:=w25) (B:=b25) (V:=u26) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=1) (b:=2116) (xs:=b25) (by decide +kernel) D n sub lin).elim
  · exact solve26 books
end EFL13M33Three.TenPivotRoot01
