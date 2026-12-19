module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1128_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1128
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1128 : TableAt 1128 :=
  ⟨EFL64Table.anchors1128, EFL64Table.rows1128, by decide +kernel, EFL64Table.valid1128⟩
private theorem row1129 : TableAt 1129 :=
  ⟨EFL64Table.anchors1129, EFL64Table.rows1129, by decide +kernel, EFL64Table.valid1129⟩
private theorem row1130 : TableAt 1130 :=
  ⟨EFL64Table.anchors1130, EFL64Table.rows1130, by decide +kernel, EFL64Table.valid1130⟩
private theorem row1131 : TableAt 1131 :=
  ⟨EFL64Table.anchors1131, EFL64Table.rows1131, by decide +kernel, EFL64Table.valid1131⟩
private theorem row1132 : TableAt 1132 :=
  ⟨EFL64Table.anchors1132, EFL64Table.rows1132, by decide +kernel, EFL64Table.valid1132⟩
private theorem row1133 : TableAt 1133 :=
  ⟨EFL64Table.anchors1133, EFL64Table.rows1133, by decide +kernel, EFL64Table.valid1133⟩
private theorem row1134 : TableAt 1134 :=
  ⟨EFL64Table.anchors1134, EFL64Table.rows1134, by decide +kernel, EFL64Table.valid1134⟩
private theorem row1135 : TableAt 1135 :=
  ⟨EFL64Table.anchors1135, EFL64Table.rows1135, by decide +kernel, EFL64Table.valid1135⟩
private theorem row1136 : TableAt 1136 :=
  ⟨EFL64Table.anchors1136, EFL64Table.rows1136, by decide +kernel, EFL64Table.valid1136⟩
private theorem row1137 : TableAt 1137 :=
  ⟨EFL64Table.anchors1137, EFL64Table.rows1137, by decide +kernel, EFL64Table.valid1137⟩
private theorem row1138 : TableAt 1138 :=
  ⟨EFL64Table.anchors1138, EFL64Table.rows1138, by decide +kernel, EFL64Table.valid1138⟩
private theorem row1139 : TableAt 1139 :=
  ⟨EFL64Table.anchors1139, EFL64Table.rows1139, by decide +kernel, EFL64Table.valid1139⟩

theorem covered : CoversRange TableAt 1128 1140 := by
  refine fromOffset (Goal := TableAt) (lo := 1128) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1128
  · exact row1129
  · exact row1130
  · exact row1131
  · exact row1132
  · exact row1133
  · exact row1134
  · exact row1135
  · exact row1136
  · exact row1137
  · exact row1138
  · exact row1139

end EFL64Assembly.TableLink1128
