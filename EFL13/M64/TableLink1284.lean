module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1284_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1284
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1284 : TableAt 1284 :=
  ⟨EFL64Table.anchors1284, EFL64Table.rows1284, by decide +kernel, EFL64Table.valid1284⟩
private theorem row1285 : TableAt 1285 :=
  ⟨EFL64Table.anchors1285, EFL64Table.rows1285, by decide +kernel, EFL64Table.valid1285⟩
private theorem row1286 : TableAt 1286 :=
  ⟨EFL64Table.anchors1286, EFL64Table.rows1286, by decide +kernel, EFL64Table.valid1286⟩
private theorem row1287 : TableAt 1287 :=
  ⟨EFL64Table.anchors1287, EFL64Table.rows1287, by decide +kernel, EFL64Table.valid1287⟩
private theorem row1288 : TableAt 1288 :=
  ⟨EFL64Table.anchors1288, EFL64Table.rows1288, by decide +kernel, EFL64Table.valid1288⟩
private theorem row1289 : TableAt 1289 :=
  ⟨EFL64Table.anchors1289, EFL64Table.rows1289, by decide +kernel, EFL64Table.valid1289⟩
private theorem row1290 : TableAt 1290 :=
  ⟨EFL64Table.anchors1290, EFL64Table.rows1290, by decide +kernel, EFL64Table.valid1290⟩
private theorem row1291 : TableAt 1291 :=
  ⟨EFL64Table.anchors1291, EFL64Table.rows1291, by decide +kernel, EFL64Table.valid1291⟩
private theorem row1292 : TableAt 1292 :=
  ⟨EFL64Table.anchors1292, EFL64Table.rows1292, by decide +kernel, EFL64Table.valid1292⟩
private theorem row1293 : TableAt 1293 :=
  ⟨EFL64Table.anchors1293, EFL64Table.rows1293, by decide +kernel, EFL64Table.valid1293⟩
private theorem row1294 : TableAt 1294 :=
  ⟨EFL64Table.anchors1294, EFL64Table.rows1294, by decide +kernel, EFL64Table.valid1294⟩
private theorem row1295 : TableAt 1295 :=
  ⟨EFL64Table.anchors1295, EFL64Table.rows1295, by decide +kernel, EFL64Table.valid1295⟩

theorem covered : CoversRange TableAt 1284 1296 := by
  refine fromOffset (Goal := TableAt) (lo := 1284) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1284
  · exact row1285
  · exact row1286
  · exact row1287
  · exact row1288
  · exact row1289
  · exact row1290
  · exact row1291
  · exact row1292
  · exact row1293
  · exact row1294
  · exact row1295

end EFL64Assembly.TableLink1284
