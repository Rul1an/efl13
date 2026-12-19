module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1260_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1260
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1260 : TableAt 1260 :=
  ⟨EFL64Table.anchors1260, EFL64Table.rows1260, by decide +kernel, EFL64Table.valid1260⟩
private theorem row1261 : TableAt 1261 :=
  ⟨EFL64Table.anchors1261, EFL64Table.rows1261, by decide +kernel, EFL64Table.valid1261⟩
private theorem row1262 : TableAt 1262 :=
  ⟨EFL64Table.anchors1262, EFL64Table.rows1262, by decide +kernel, EFL64Table.valid1262⟩
private theorem row1263 : TableAt 1263 :=
  ⟨EFL64Table.anchors1263, EFL64Table.rows1263, by decide +kernel, EFL64Table.valid1263⟩
private theorem row1264 : TableAt 1264 :=
  ⟨EFL64Table.anchors1264, EFL64Table.rows1264, by decide +kernel, EFL64Table.valid1264⟩
private theorem row1265 : TableAt 1265 :=
  ⟨EFL64Table.anchors1265, EFL64Table.rows1265, by decide +kernel, EFL64Table.valid1265⟩
private theorem row1266 : TableAt 1266 :=
  ⟨EFL64Table.anchors1266, EFL64Table.rows1266, by decide +kernel, EFL64Table.valid1266⟩
private theorem row1267 : TableAt 1267 :=
  ⟨EFL64Table.anchors1267, EFL64Table.rows1267, by decide +kernel, EFL64Table.valid1267⟩
private theorem row1268 : TableAt 1268 :=
  ⟨EFL64Table.anchors1268, EFL64Table.rows1268, by decide +kernel, EFL64Table.valid1268⟩
private theorem row1269 : TableAt 1269 :=
  ⟨EFL64Table.anchors1269, EFL64Table.rows1269, by decide +kernel, EFL64Table.valid1269⟩
private theorem row1270 : TableAt 1270 :=
  ⟨EFL64Table.anchors1270, EFL64Table.rows1270, by decide +kernel, EFL64Table.valid1270⟩
private theorem row1271 : TableAt 1271 :=
  ⟨EFL64Table.anchors1271, EFL64Table.rows1271, by decide +kernel, EFL64Table.valid1271⟩

theorem covered : CoversRange TableAt 1260 1272 := by
  refine fromOffset (Goal := TableAt) (lo := 1260) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1260
  · exact row1261
  · exact row1262
  · exact row1263
  · exact row1264
  · exact row1265
  · exact row1266
  · exact row1267
  · exact row1268
  · exact row1269
  · exact row1270
  · exact row1271

end EFL64Assembly.TableLink1260
