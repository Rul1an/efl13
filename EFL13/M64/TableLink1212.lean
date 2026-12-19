module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1212_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1212
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1212 : TableAt 1212 :=
  ⟨EFL64Table.anchors1212, EFL64Table.rows1212, by decide +kernel, EFL64Table.valid1212⟩
private theorem row1213 : TableAt 1213 :=
  ⟨EFL64Table.anchors1213, EFL64Table.rows1213, by decide +kernel, EFL64Table.valid1213⟩
private theorem row1214 : TableAt 1214 :=
  ⟨EFL64Table.anchors1214, EFL64Table.rows1214, by decide +kernel, EFL64Table.valid1214⟩
private theorem row1215 : TableAt 1215 :=
  ⟨EFL64Table.anchors1215, EFL64Table.rows1215, by decide +kernel, EFL64Table.valid1215⟩
private theorem row1216 : TableAt 1216 :=
  ⟨EFL64Table.anchors1216, EFL64Table.rows1216, by decide +kernel, EFL64Table.valid1216⟩
private theorem row1217 : TableAt 1217 :=
  ⟨EFL64Table.anchors1217, EFL64Table.rows1217, by decide +kernel, EFL64Table.valid1217⟩
private theorem row1218 : TableAt 1218 :=
  ⟨EFL64Table.anchors1218, EFL64Table.rows1218, by decide +kernel, EFL64Table.valid1218⟩
private theorem row1219 : TableAt 1219 :=
  ⟨EFL64Table.anchors1219, EFL64Table.rows1219, by decide +kernel, EFL64Table.valid1219⟩
private theorem row1220 : TableAt 1220 :=
  ⟨EFL64Table.anchors1220, EFL64Table.rows1220, by decide +kernel, EFL64Table.valid1220⟩
private theorem row1221 : TableAt 1221 :=
  ⟨EFL64Table.anchors1221, EFL64Table.rows1221, by decide +kernel, EFL64Table.valid1221⟩
private theorem row1222 : TableAt 1222 :=
  ⟨EFL64Table.anchors1222, EFL64Table.rows1222, by decide +kernel, EFL64Table.valid1222⟩
private theorem row1223 : TableAt 1223 :=
  ⟨EFL64Table.anchors1223, EFL64Table.rows1223, by decide +kernel, EFL64Table.valid1223⟩

theorem covered : CoversRange TableAt 1212 1224 := by
  refine fromOffset (Goal := TableAt) (lo := 1212) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1212
  · exact row1213
  · exact row1214
  · exact row1215
  · exact row1216
  · exact row1217
  · exact row1218
  · exact row1219
  · exact row1220
  · exact row1221
  · exact row1222
  · exact row1223

end EFL64Assembly.TableLink1212
