module
public import EFL13.M33Three.TenPivotRoot01.Step29

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u28 : List Nat := [56, 4356, 4612, 5124, 5184, 5248, 5376, 5632]
private def w28 : Moves := [(4356,3582863703552528),
(4612,3582799279043088)]
private def b28 : List Nat := [56, 5184, 5248, 5632]
theorem solve28 (books : Books) : Sol 5 (decoded core) (decoded u28) := by
  apply table_step (p:=4356) (rows:=w28) (B:=b28) (V:=u29) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=1) (b:=4356) (xs:=b28) (by decide +kernel) D n sub lin).elim
  · exact solve29 books
end EFL13M33Three.TenPivotRoot01
