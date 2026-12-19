module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1092_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1092
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1092 : TableAt 1092 :=
  ⟨EFL64Table.anchors1092, EFL64Table.rows1092, by decide +kernel, EFL64Table.valid1092⟩
private theorem row1093 : TableAt 1093 :=
  ⟨EFL64Table.anchors1093, EFL64Table.rows1093, by decide +kernel, EFL64Table.valid1093⟩
private theorem row1094 : TableAt 1094 :=
  ⟨EFL64Table.anchors1094, EFL64Table.rows1094, by decide +kernel, EFL64Table.valid1094⟩
private theorem row1095 : TableAt 1095 :=
  ⟨EFL64Table.anchors1095, EFL64Table.rows1095, by decide +kernel, EFL64Table.valid1095⟩
private theorem row1096 : TableAt 1096 :=
  ⟨EFL64Table.anchors1096, EFL64Table.rows1096, by decide +kernel, EFL64Table.valid1096⟩
private theorem row1097 : TableAt 1097 :=
  ⟨EFL64Table.anchors1097, EFL64Table.rows1097, by decide +kernel, EFL64Table.valid1097⟩
private theorem row1098 : TableAt 1098 :=
  ⟨EFL64Table.anchors1098, EFL64Table.rows1098, by decide +kernel, EFL64Table.valid1098⟩
private theorem row1099 : TableAt 1099 :=
  ⟨EFL64Table.anchors1099, EFL64Table.rows1099, by decide +kernel, EFL64Table.valid1099⟩
private theorem row1100 : TableAt 1100 :=
  ⟨EFL64Table.anchors1100, EFL64Table.rows1100, by decide +kernel, EFL64Table.valid1100⟩
private theorem row1101 : TableAt 1101 :=
  ⟨EFL64Table.anchors1101, EFL64Table.rows1101, by decide +kernel, EFL64Table.valid1101⟩
private theorem row1102 : TableAt 1102 :=
  ⟨EFL64Table.anchors1102, EFL64Table.rows1102, by decide +kernel, EFL64Table.valid1102⟩
private theorem row1103 : TableAt 1103 :=
  ⟨EFL64Table.anchors1103, EFL64Table.rows1103, by decide +kernel, EFL64Table.valid1103⟩

theorem covered : CoversRange TableAt 1092 1104 := by
  refine fromOffset (Goal := TableAt) (lo := 1092) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1092
  · exact row1093
  · exact row1094
  · exact row1095
  · exact row1096
  · exact row1097
  · exact row1098
  · exact row1099
  · exact row1100
  · exact row1101
  · exact row1102
  · exact row1103

end EFL64Assembly.TableLink1092
