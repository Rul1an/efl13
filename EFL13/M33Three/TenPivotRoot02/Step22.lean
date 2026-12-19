module
public import EFL13.M33Three.TenPivotRoot02.Step23

@[expose] public section
namespace EFL13M33Three.TenPivotRoot02
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u22 : List Nat := [1156, 2308, 4612]
private def w22 : Moves := [(1156,3582863703552528)]
private def b22 : List Nat := [2308, 4612]
theorem solve22 (books : Books) : Sol 5 (decoded core) (decoded u22) := by
  apply table_step (p:=1156) (rows:=w22) (B:=b22) (V:=u23) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=2) (b:=1156) (xs:=b22) (by decide +kernel) D n sub lin).elim
  · exact solve23 books
end EFL13M33Three.TenPivotRoot02
