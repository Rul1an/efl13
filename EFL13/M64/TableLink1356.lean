module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1356_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1356
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1356 : TableAt 1356 :=
  ⟨EFL64Table.anchors1356, EFL64Table.rows1356, by decide +kernel, EFL64Table.valid1356⟩
private theorem row1357 : TableAt 1357 :=
  ⟨EFL64Table.anchors1357, EFL64Table.rows1357, by decide +kernel, EFL64Table.valid1357⟩
private theorem row1358 : TableAt 1358 :=
  ⟨EFL64Table.anchors1358, EFL64Table.rows1358, by decide +kernel, EFL64Table.valid1358⟩
private theorem row1359 : TableAt 1359 :=
  ⟨EFL64Table.anchors1359, EFL64Table.rows1359, by decide +kernel, EFL64Table.valid1359⟩
private theorem row1360 : TableAt 1360 :=
  ⟨EFL64Table.anchors1360, EFL64Table.rows1360, by decide +kernel, EFL64Table.valid1360⟩
private theorem row1361 : TableAt 1361 :=
  ⟨EFL64Table.anchors1361, EFL64Table.rows1361, by decide +kernel, EFL64Table.valid1361⟩
private theorem row1362 : TableAt 1362 :=
  ⟨EFL64Table.anchors1362, EFL64Table.rows1362, by decide +kernel, EFL64Table.valid1362⟩
private theorem row1363 : TableAt 1363 :=
  ⟨EFL64Table.anchors1363, EFL64Table.rows1363, by decide +kernel, EFL64Table.valid1363⟩
private theorem row1364 : TableAt 1364 :=
  ⟨EFL64Table.anchors1364, EFL64Table.rows1364, by decide +kernel, EFL64Table.valid1364⟩
private theorem row1365 : TableAt 1365 :=
  ⟨EFL64Table.anchors1365, EFL64Table.rows1365, by decide +kernel, EFL64Table.valid1365⟩
private theorem row1366 : TableAt 1366 :=
  ⟨EFL64Table.anchors1366, EFL64Table.rows1366, by decide +kernel, EFL64Table.valid1366⟩
private theorem row1367 : TableAt 1367 :=
  ⟨EFL64Table.anchors1367, EFL64Table.rows1367, by decide +kernel, EFL64Table.valid1367⟩

theorem covered : CoversRange TableAt 1356 1368 := by
  refine fromOffset (Goal := TableAt) (lo := 1356) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1356
  · exact row1357
  · exact row1358
  · exact row1359
  · exact row1360
  · exact row1361
  · exact row1362
  · exact row1363
  · exact row1364
  · exact row1365
  · exact row1366
  · exact row1367

end EFL64Assembly.TableLink1356
