module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1176_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1176
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1176 : TableAt 1176 :=
  ⟨EFL64Table.anchors1176, EFL64Table.rows1176, by decide +kernel, EFL64Table.valid1176⟩
private theorem row1177 : TableAt 1177 :=
  ⟨EFL64Table.anchors1177, EFL64Table.rows1177, by decide +kernel, EFL64Table.valid1177⟩
private theorem row1178 : TableAt 1178 :=
  ⟨EFL64Table.anchors1178, EFL64Table.rows1178, by decide +kernel, EFL64Table.valid1178⟩
private theorem row1179 : TableAt 1179 :=
  ⟨EFL64Table.anchors1179, EFL64Table.rows1179, by decide +kernel, EFL64Table.valid1179⟩
private theorem row1180 : TableAt 1180 :=
  ⟨EFL64Table.anchors1180, EFL64Table.rows1180, by decide +kernel, EFL64Table.valid1180⟩
private theorem row1181 : TableAt 1181 :=
  ⟨EFL64Table.anchors1181, EFL64Table.rows1181, by decide +kernel, EFL64Table.valid1181⟩
private theorem row1182 : TableAt 1182 :=
  ⟨EFL64Table.anchors1182, EFL64Table.rows1182, by decide +kernel, EFL64Table.valid1182⟩
private theorem row1183 : TableAt 1183 :=
  ⟨EFL64Table.anchors1183, EFL64Table.rows1183, by decide +kernel, EFL64Table.valid1183⟩
private theorem row1184 : TableAt 1184 :=
  ⟨EFL64Table.anchors1184, EFL64Table.rows1184, by decide +kernel, EFL64Table.valid1184⟩
private theorem row1185 : TableAt 1185 :=
  ⟨EFL64Table.anchors1185, EFL64Table.rows1185, by decide +kernel, EFL64Table.valid1185⟩
private theorem row1186 : TableAt 1186 :=
  ⟨EFL64Table.anchors1186, EFL64Table.rows1186, by decide +kernel, EFL64Table.valid1186⟩
private theorem row1187 : TableAt 1187 :=
  ⟨EFL64Table.anchors1187, EFL64Table.rows1187, by decide +kernel, EFL64Table.valid1187⟩

theorem covered : CoversRange TableAt 1176 1188 := by
  refine fromOffset (Goal := TableAt) (lo := 1176) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1176
  · exact row1177
  · exact row1178
  · exact row1179
  · exact row1180
  · exact row1181
  · exact row1182
  · exact row1183
  · exact row1184
  · exact row1185
  · exact row1186
  · exact row1187

end EFL64Assembly.TableLink1176
