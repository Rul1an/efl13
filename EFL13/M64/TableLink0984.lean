module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0984_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0984
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row984 : TableAt 984 :=
  ⟨EFL64Table.anchors984, EFL64Table.rows984, by decide +kernel, EFL64Table.valid984⟩
private theorem row985 : TableAt 985 :=
  ⟨EFL64Table.anchors985, EFL64Table.rows985, by decide +kernel, EFL64Table.valid985⟩
private theorem row986 : TableAt 986 :=
  ⟨EFL64Table.anchors986, EFL64Table.rows986, by decide +kernel, EFL64Table.valid986⟩
private theorem row987 : TableAt 987 :=
  ⟨EFL64Table.anchors987, EFL64Table.rows987, by decide +kernel, EFL64Table.valid987⟩
private theorem row988 : TableAt 988 :=
  ⟨EFL64Table.anchors988, EFL64Table.rows988, by decide +kernel, EFL64Table.valid988⟩
private theorem row989 : TableAt 989 :=
  ⟨EFL64Table.anchors989, EFL64Table.rows989, by decide +kernel, EFL64Table.valid989⟩
private theorem row990 : TableAt 990 :=
  ⟨EFL64Table.anchors990, EFL64Table.rows990, by decide +kernel, EFL64Table.valid990⟩
private theorem row991 : TableAt 991 :=
  ⟨EFL64Table.anchors991, EFL64Table.rows991, by decide +kernel, EFL64Table.valid991⟩
private theorem row992 : TableAt 992 :=
  ⟨EFL64Table.anchors992, EFL64Table.rows992, by decide +kernel, EFL64Table.valid992⟩
private theorem row993 : TableAt 993 :=
  ⟨EFL64Table.anchors993, EFL64Table.rows993, by decide +kernel, EFL64Table.valid993⟩
private theorem row994 : TableAt 994 :=
  ⟨EFL64Table.anchors994, EFL64Table.rows994, by decide +kernel, EFL64Table.valid994⟩
private theorem row995 : TableAt 995 :=
  ⟨EFL64Table.anchors995, EFL64Table.rows995, by decide +kernel, EFL64Table.valid995⟩

theorem covered : CoversRange TableAt 984 996 := by
  refine fromOffset (Goal := TableAt) (lo := 984) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row984
  · exact row985
  · exact row986
  · exact row987
  · exact row988
  · exact row989
  · exact row990
  · exact row991
  · exact row992
  · exact row993
  · exact row994
  · exact row995

end EFL64Assembly.TableLink0984
