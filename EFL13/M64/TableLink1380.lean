module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1380_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1380
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1380 : TableAt 1380 :=
  ⟨EFL64Table.anchors1380, EFL64Table.rows1380, by decide +kernel, EFL64Table.valid1380⟩
private theorem row1381 : TableAt 1381 :=
  ⟨EFL64Table.anchors1381, EFL64Table.rows1381, by decide +kernel, EFL64Table.valid1381⟩
private theorem row1382 : TableAt 1382 :=
  ⟨EFL64Table.anchors1382, EFL64Table.rows1382, by decide +kernel, EFL64Table.valid1382⟩
private theorem row1383 : TableAt 1383 :=
  ⟨EFL64Table.anchors1383, EFL64Table.rows1383, by decide +kernel, EFL64Table.valid1383⟩
private theorem row1384 : TableAt 1384 :=
  ⟨EFL64Table.anchors1384, EFL64Table.rows1384, by decide +kernel, EFL64Table.valid1384⟩
private theorem row1385 : TableAt 1385 :=
  ⟨EFL64Table.anchors1385, EFL64Table.rows1385, by decide +kernel, EFL64Table.valid1385⟩
private theorem row1386 : TableAt 1386 :=
  ⟨EFL64Table.anchors1386, EFL64Table.rows1386, by decide +kernel, EFL64Table.valid1386⟩
private theorem row1387 : TableAt 1387 :=
  ⟨EFL64Table.anchors1387, EFL64Table.rows1387, by decide +kernel, EFL64Table.valid1387⟩
private theorem row1388 : TableAt 1388 :=
  ⟨EFL64Table.anchors1388, EFL64Table.rows1388, by decide +kernel, EFL64Table.valid1388⟩
private theorem row1389 : TableAt 1389 :=
  ⟨EFL64Table.anchors1389, EFL64Table.rows1389, by decide +kernel, EFL64Table.valid1389⟩
private theorem row1390 : TableAt 1390 :=
  ⟨EFL64Table.anchors1390, EFL64Table.rows1390, by decide +kernel, EFL64Table.valid1390⟩
private theorem row1391 : TableAt 1391 :=
  ⟨EFL64Table.anchors1391, EFL64Table.rows1391, by decide +kernel, EFL64Table.valid1391⟩

theorem covered : CoversRange TableAt 1380 1392 := by
  refine fromOffset (Goal := TableAt) (lo := 1380) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1380
  · exact row1381
  · exact row1382
  · exact row1383
  · exact row1384
  · exact row1385
  · exact row1386
  · exact row1387
  · exact row1388
  · exact row1389
  · exact row1390
  · exact row1391

end EFL64Assembly.TableLink1380
