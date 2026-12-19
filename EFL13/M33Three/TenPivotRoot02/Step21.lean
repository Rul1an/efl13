module
public import EFL13.M33Three.TenPivotRoot02.Step22

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u21 : List Nat := [1156, 2308, 4612, 4736, 5632]
private def w21 : Moves := [(4736,3582863703552528),
(5632,2682583529042448)]
private def b21 : List Nat := [1156, 2308]
theorem solve21 (books : Books) : Sol 5 (decoded core) (decoded u21) := by
  apply table_step (p:=4736) (rows:=w21) (B:=b21) (V:=u22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=2) (b:=4736) (xs:=b21) (by decide +kernel) D n sub lin).elim
  · exact solve22 books
end EFL13M33Three.TenPivotRoot02
