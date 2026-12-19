module
public import EFL13.M33Three.TenPivotRoot01.Step31

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u30 : List Nat := [56, 5124, 5376, 5632]
private def w30 : Moves := [(5376,3582863703552528),
(5632,3582799279043088)]
private def b30 : List Nat := [56]
theorem solve30 (books : Books) : Sol 5 (decoded core) (decoded u30) := by
  apply table_step (p:=5376) (rows:=w30) (B:=b30) (V:=u31) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=1) (b:=5376) (xs:=b30) (by decide +kernel) D n sub lin).elim
  · exact solve31 books
end EFL13M33Three.TenPivotRoot01
