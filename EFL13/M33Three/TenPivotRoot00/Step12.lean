module
public import EFL13.M33Three.TenPivotRoot00.Domain

@[expose] public section
namespace EFL13M33Three.TenPivotRoot00
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u12 : List Nat := [28]
private def w12 : Moves := [(28,3582863703552528)]
private def b12 : List Nat := []
theorem solve12 (_books : Books) : Sol 5 (decoded core) (decoded u12) := by
  apply table_step (p:=28) (rows:=w12) (B:=b12) (V:=([] : List Nat)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=0) (b:=28) (xs:=b12) (by decide +kernel) D n sub lin).elim
  · exact no_domain
end EFL13M33Three.TenPivotRoot00
