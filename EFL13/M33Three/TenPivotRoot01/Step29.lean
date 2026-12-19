module
public import EFL13.M33Three.TenPivotRoot01.Step30

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u29 : List Nat := [56, 5124, 5184, 5248, 5376, 5632]
private def w29 : Moves := [(5184,3582863703552528),
(5248,3582863451894288)]
private def b29 : List Nat := [56]
theorem solve29 (books : Books) : Sol 5 (decoded core) (decoded u29) := by
  apply table_step (p:=5184) (rows:=w29) (B:=b29) (V:=u30) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=1) (b:=5184) (xs:=b29) (by decide +kernel) D n sub lin).elim
  · exact solve30 books
end EFL13M33Three.TenPivotRoot01
