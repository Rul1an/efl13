module
public import EFL13.M33Three.TenPivotRoot06.Domain

@[expose] public section
namespace EFL13M33Three.TenPivotRoot06
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u5 : List Nat := [2564, 5124]
private def w5 : Moves := [(2564,3582863703552528),
(5124,3317950120735248)]
private def b5 : List Nat := [5124]
theorem solve5 (_books : Books) : Sol 5 (decoded core) (decoded u5) := by
  apply table_step (p:=2564) (rows:=w5) (B:=b5) (V:=([] : List Nat)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=6) (b:=2564) (xs:=b5) (by decide +kernel) D n sub lin).elim
  · exact no_domain
end EFL13M33Three.TenPivotRoot06
