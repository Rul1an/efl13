module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1188_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1188
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1188 : TableAt 1188 :=
  ⟨EFL64Table.anchors1188, EFL64Table.rows1188, by decide +kernel, EFL64Table.valid1188⟩
private theorem row1189 : TableAt 1189 :=
  ⟨EFL64Table.anchors1189, EFL64Table.rows1189, by decide +kernel, EFL64Table.valid1189⟩
private theorem row1190 : TableAt 1190 :=
  ⟨EFL64Table.anchors1190, EFL64Table.rows1190, by decide +kernel, EFL64Table.valid1190⟩
private theorem row1191 : TableAt 1191 :=
  ⟨EFL64Table.anchors1191, EFL64Table.rows1191, by decide +kernel, EFL64Table.valid1191⟩
private theorem row1192 : TableAt 1192 :=
  ⟨EFL64Table.anchors1192, EFL64Table.rows1192, by decide +kernel, EFL64Table.valid1192⟩
private theorem row1193 : TableAt 1193 :=
  ⟨EFL64Table.anchors1193, EFL64Table.rows1193, by decide +kernel, EFL64Table.valid1193⟩
private theorem row1194 : TableAt 1194 :=
  ⟨EFL64Table.anchors1194, EFL64Table.rows1194, by decide +kernel, EFL64Table.valid1194⟩
private theorem row1195 : TableAt 1195 :=
  ⟨EFL64Table.anchors1195, EFL64Table.rows1195, by decide +kernel, EFL64Table.valid1195⟩
private theorem row1196 : TableAt 1196 :=
  ⟨EFL64Table.anchors1196, EFL64Table.rows1196, by decide +kernel, EFL64Table.valid1196⟩
private theorem row1197 : TableAt 1197 :=
  ⟨EFL64Table.anchors1197, EFL64Table.rows1197, by decide +kernel, EFL64Table.valid1197⟩
private theorem row1198 : TableAt 1198 :=
  ⟨EFL64Table.anchors1198, EFL64Table.rows1198, by decide +kernel, EFL64Table.valid1198⟩
private theorem row1199 : TableAt 1199 :=
  ⟨EFL64Table.anchors1199, EFL64Table.rows1199, by decide +kernel, EFL64Table.valid1199⟩

theorem covered : CoversRange TableAt 1188 1200 := by
  refine fromOffset (Goal := TableAt) (lo := 1188) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1188
  · exact row1189
  · exact row1190
  · exact row1191
  · exact row1192
  · exact row1193
  · exact row1194
  · exact row1195
  · exact row1196
  · exact row1197
  · exact row1198
  · exact row1199

end EFL64Assembly.TableLink1188
