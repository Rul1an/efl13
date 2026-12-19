module
public import EFL13.M33Three.TenPivotRoot03.Domain

@[expose] public section
namespace EFL13M33Three.TenPivotRoot03
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot ExtraPalette Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def u17 : List Nat := [4612]
private def w17 : Moves := [(4612,3582863703552528)]
private def b17 : List Nat := []
theorem solve17 (_books : Books) : Sol 5 (decoded core) (decoded u17) := by
  apply table_step (p:=4612) (rows:=w17) (B:=b17) (V:=([] : List Nat)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D n sub lin
    exact (impossible (a:=3) (b:=4612) (xs:=b17) (by decide +kernel) D n sub lin).elim
  · exact no_domain
end EFL13M33Three.TenPivotRoot03
