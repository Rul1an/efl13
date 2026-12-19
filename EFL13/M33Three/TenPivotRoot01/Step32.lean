module
public import EFL13.M33Three.TenPivotRoot01.Domain

@[expose] public section
namespace EFL13M33Three.TenPivotRoot01
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u32 : List Nat := [5124]
private def w32 : Moves := [(5124,3582863703552528)]
private def b32 : List Nat := []
theorem solve32 (_books : Books) : Sol 5 (decoded core) (decoded u32) := by
  apply table_step (p:=5124) (rows:=w32) (B:=b32) (V:=([] : List Nat)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=1) (b:=5124) (xs:=b32) (by decide +kernel) D n sub lin).elim
  · exact no_domain
end EFL13M33Three.TenPivotRoot01
