module
public import EFL13.M33Three.TenPivotRoot03.Step17

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u16 : List Nat := [4612, 4736, 4864]
private def w16 : Moves := [(4736,3582863703552528),
(4864,3582859677020688)]
private def b16 : List Nat := []
theorem solve16 (books : Books) : Sol 5 (decoded core) (decoded u16) := by
  apply table_step (p:=4736) (rows:=w16) (B:=b16) (V:=u17) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=3) (b:=4736) (xs:=b16) (by decide +kernel) D n sub lin).elim
  · exact solve17 books
end EFL13M33Three.TenPivotRoot03
