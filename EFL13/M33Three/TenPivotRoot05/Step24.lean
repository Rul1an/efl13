module
public import EFL13.M33Three.TenPivotRoot05.Domain

@[expose] public section
namespace EFL13M33Three.TenPivotRoot05
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u24 : List Nat := [5376]
private def w24 : Moves := [(5376,3582863703552528)]
private def b24 : List Nat := []
theorem solve24 (_books : Books) : Sol 5 (decoded core) (decoded u24) := by
  apply table_step (p:=5376) (rows:=w24) (B:=b24) (V:=([] : List Nat)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=5) (b:=5376) (xs:=b24) (by decide +kernel) D n sub lin).elim
  · exact no_domain
end EFL13M33Three.TenPivotRoot05
