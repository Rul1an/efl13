module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1272_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1272
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1272 : TableAt 1272 :=
  ⟨EFL64Table.anchors1272, EFL64Table.rows1272, by decide +kernel, EFL64Table.valid1272⟩
private theorem row1273 : TableAt 1273 :=
  ⟨EFL64Table.anchors1273, EFL64Table.rows1273, by decide +kernel, EFL64Table.valid1273⟩
private theorem row1274 : TableAt 1274 :=
  ⟨EFL64Table.anchors1274, EFL64Table.rows1274, by decide +kernel, EFL64Table.valid1274⟩
private theorem row1275 : TableAt 1275 :=
  ⟨EFL64Table.anchors1275, EFL64Table.rows1275, by decide +kernel, EFL64Table.valid1275⟩
private theorem row1276 : TableAt 1276 :=
  ⟨EFL64Table.anchors1276, EFL64Table.rows1276, by decide +kernel, EFL64Table.valid1276⟩
private theorem row1277 : TableAt 1277 :=
  ⟨EFL64Table.anchors1277, EFL64Table.rows1277, by decide +kernel, EFL64Table.valid1277⟩
private theorem row1278 : TableAt 1278 :=
  ⟨EFL64Table.anchors1278, EFL64Table.rows1278, by decide +kernel, EFL64Table.valid1278⟩
private theorem row1279 : TableAt 1279 :=
  ⟨EFL64Table.anchors1279, EFL64Table.rows1279, by decide +kernel, EFL64Table.valid1279⟩
private theorem row1280 : TableAt 1280 :=
  ⟨EFL64Table.anchors1280, EFL64Table.rows1280, by decide +kernel, EFL64Table.valid1280⟩
private theorem row1281 : TableAt 1281 :=
  ⟨EFL64Table.anchors1281, EFL64Table.rows1281, by decide +kernel, EFL64Table.valid1281⟩
private theorem row1282 : TableAt 1282 :=
  ⟨EFL64Table.anchors1282, EFL64Table.rows1282, by decide +kernel, EFL64Table.valid1282⟩
private theorem row1283 : TableAt 1283 :=
  ⟨EFL64Table.anchors1283, EFL64Table.rows1283, by decide +kernel, EFL64Table.valid1283⟩

theorem covered : CoversRange TableAt 1272 1284 := by
  refine fromOffset (Goal := TableAt) (lo := 1272) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1272
  · exact row1273
  · exact row1274
  · exact row1275
  · exact row1276
  · exact row1277
  · exact row1278
  · exact row1279
  · exact row1280
  · exact row1281
  · exact row1282
  · exact row1283

end EFL64Assembly.TableLink1272
