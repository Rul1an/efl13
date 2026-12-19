module
public import EFL13.M33Three.TenPivotRoot02.Step17

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u16 : List Nat := [1156, 1284, 1540, 1664, 2180, 2308, 2564, 2688, 4228, 4356, 4612, 4736, 5248, 5376, 5632]
private def w16 : Moves := [(1284,3582863703552528),
(2180,2682583529042448)]
private def b16 : List Nat := [1664, 2180, 2564, 2688, 4228, 4612, 4736, 5248, 5632]
theorem solve16 (books : Books) : Sol 5 (decoded core) (decoded u16) := by
  apply table_step (p:=1284) (rows:=w16) (B:=b16) (V:=u17) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=2) (b:=1284) (xs:=b16) (by decide +kernel) D n sub lin).elim
  · exact solve17 books
end EFL13M33Three.TenPivotRoot02
