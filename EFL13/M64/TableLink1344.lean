module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1344_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1344
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1344 : TableAt 1344 :=
  ⟨EFL64Table.anchors1344, EFL64Table.rows1344, by decide +kernel, EFL64Table.valid1344⟩
private theorem row1345 : TableAt 1345 :=
  ⟨EFL64Table.anchors1345, EFL64Table.rows1345, by decide +kernel, EFL64Table.valid1345⟩
private theorem row1346 : TableAt 1346 :=
  ⟨EFL64Table.anchors1346, EFL64Table.rows1346, by decide +kernel, EFL64Table.valid1346⟩
private theorem row1347 : TableAt 1347 :=
  ⟨EFL64Table.anchors1347, EFL64Table.rows1347, by decide +kernel, EFL64Table.valid1347⟩
private theorem row1348 : TableAt 1348 :=
  ⟨EFL64Table.anchors1348, EFL64Table.rows1348, by decide +kernel, EFL64Table.valid1348⟩
private theorem row1349 : TableAt 1349 :=
  ⟨EFL64Table.anchors1349, EFL64Table.rows1349, by decide +kernel, EFL64Table.valid1349⟩
private theorem row1350 : TableAt 1350 :=
  ⟨EFL64Table.anchors1350, EFL64Table.rows1350, by decide +kernel, EFL64Table.valid1350⟩
private theorem row1351 : TableAt 1351 :=
  ⟨EFL64Table.anchors1351, EFL64Table.rows1351, by decide +kernel, EFL64Table.valid1351⟩
private theorem row1352 : TableAt 1352 :=
  ⟨EFL64Table.anchors1352, EFL64Table.rows1352, by decide +kernel, EFL64Table.valid1352⟩
private theorem row1353 : TableAt 1353 :=
  ⟨EFL64Table.anchors1353, EFL64Table.rows1353, by decide +kernel, EFL64Table.valid1353⟩
private theorem row1354 : TableAt 1354 :=
  ⟨EFL64Table.anchors1354, EFL64Table.rows1354, by decide +kernel, EFL64Table.valid1354⟩
private theorem row1355 : TableAt 1355 :=
  ⟨EFL64Table.anchors1355, EFL64Table.rows1355, by decide +kernel, EFL64Table.valid1355⟩

theorem covered : CoversRange TableAt 1344 1356 := by
  refine fromOffset (Goal := TableAt) (lo := 1344) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1344
  · exact row1345
  · exact row1346
  · exact row1347
  · exact row1348
  · exact row1349
  · exact row1350
  · exact row1351
  · exact row1352
  · exact row1353
  · exact row1354
  · exact row1355

end EFL64Assembly.TableLink1344
