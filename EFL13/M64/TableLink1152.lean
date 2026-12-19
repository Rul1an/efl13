module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1152_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1152
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1152 : TableAt 1152 :=
  ⟨EFL64Table.anchors1152, EFL64Table.rows1152, by decide +kernel, EFL64Table.valid1152⟩
private theorem row1153 : TableAt 1153 :=
  ⟨EFL64Table.anchors1153, EFL64Table.rows1153, by decide +kernel, EFL64Table.valid1153⟩
private theorem row1154 : TableAt 1154 :=
  ⟨EFL64Table.anchors1154, EFL64Table.rows1154, by decide +kernel, EFL64Table.valid1154⟩
private theorem row1155 : TableAt 1155 :=
  ⟨EFL64Table.anchors1155, EFL64Table.rows1155, by decide +kernel, EFL64Table.valid1155⟩
private theorem row1156 : TableAt 1156 :=
  ⟨EFL64Table.anchors1156, EFL64Table.rows1156, by decide +kernel, EFL64Table.valid1156⟩
private theorem row1157 : TableAt 1157 :=
  ⟨EFL64Table.anchors1157, EFL64Table.rows1157, by decide +kernel, EFL64Table.valid1157⟩
private theorem row1158 : TableAt 1158 :=
  ⟨EFL64Table.anchors1158, EFL64Table.rows1158, by decide +kernel, EFL64Table.valid1158⟩
private theorem row1159 : TableAt 1159 :=
  ⟨EFL64Table.anchors1159, EFL64Table.rows1159, by decide +kernel, EFL64Table.valid1159⟩
private theorem row1160 : TableAt 1160 :=
  ⟨EFL64Table.anchors1160, EFL64Table.rows1160, by decide +kernel, EFL64Table.valid1160⟩
private theorem row1161 : TableAt 1161 :=
  ⟨EFL64Table.anchors1161, EFL64Table.rows1161, by decide +kernel, EFL64Table.valid1161⟩
private theorem row1162 : TableAt 1162 :=
  ⟨EFL64Table.anchors1162, EFL64Table.rows1162, by decide +kernel, EFL64Table.valid1162⟩
private theorem row1163 : TableAt 1163 :=
  ⟨EFL64Table.anchors1163, EFL64Table.rows1163, by decide +kernel, EFL64Table.valid1163⟩

theorem covered : CoversRange TableAt 1152 1164 := by
  refine fromOffset (Goal := TableAt) (lo := 1152) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1152
  · exact row1153
  · exact row1154
  · exact row1155
  · exact row1156
  · exact row1157
  · exact row1158
  · exact row1159
  · exact row1160
  · exact row1161
  · exact row1162
  · exact row1163

end EFL64Assembly.TableLink1152
