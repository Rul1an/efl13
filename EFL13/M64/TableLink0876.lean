module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0876_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0876
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row876 : TableAt 876 :=
  ⟨EFL64Table.anchors876, EFL64Table.rows876, by decide +kernel, EFL64Table.valid876⟩
private theorem row877 : TableAt 877 :=
  ⟨EFL64Table.anchors877, EFL64Table.rows877, by decide +kernel, EFL64Table.valid877⟩
private theorem row878 : TableAt 878 :=
  ⟨EFL64Table.anchors878, EFL64Table.rows878, by decide +kernel, EFL64Table.valid878⟩
private theorem row879 : TableAt 879 :=
  ⟨EFL64Table.anchors879, EFL64Table.rows879, by decide +kernel, EFL64Table.valid879⟩
private theorem row880 : TableAt 880 :=
  ⟨EFL64Table.anchors880, EFL64Table.rows880, by decide +kernel, EFL64Table.valid880⟩
private theorem row881 : TableAt 881 :=
  ⟨EFL64Table.anchors881, EFL64Table.rows881, by decide +kernel, EFL64Table.valid881⟩
private theorem row882 : TableAt 882 :=
  ⟨EFL64Table.anchors882, EFL64Table.rows882, by decide +kernel, EFL64Table.valid882⟩
private theorem row883 : TableAt 883 :=
  ⟨EFL64Table.anchors883, EFL64Table.rows883, by decide +kernel, EFL64Table.valid883⟩
private theorem row884 : TableAt 884 :=
  ⟨EFL64Table.anchors884, EFL64Table.rows884, by decide +kernel, EFL64Table.valid884⟩
private theorem row885 : TableAt 885 :=
  ⟨EFL64Table.anchors885, EFL64Table.rows885, by decide +kernel, EFL64Table.valid885⟩
private theorem row886 : TableAt 886 :=
  ⟨EFL64Table.anchors886, EFL64Table.rows886, by decide +kernel, EFL64Table.valid886⟩
private theorem row887 : TableAt 887 :=
  ⟨EFL64Table.anchors887, EFL64Table.rows887, by decide +kernel, EFL64Table.valid887⟩

theorem covered : CoversRange TableAt 876 888 := by
  refine fromOffset (Goal := TableAt) (lo := 876) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row876
  · exact row877
  · exact row878
  · exact row879
  · exact row880
  · exact row881
  · exact row882
  · exact row883
  · exact row884
  · exact row885
  · exact row886
  · exact row887

end EFL64Assembly.TableLink0876
