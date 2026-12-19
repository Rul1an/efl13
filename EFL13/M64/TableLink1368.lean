module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1368_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1368
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1368 : TableAt 1368 :=
  ⟨EFL64Table.anchors1368, EFL64Table.rows1368, by decide +kernel, EFL64Table.valid1368⟩
private theorem row1369 : TableAt 1369 :=
  ⟨EFL64Table.anchors1369, EFL64Table.rows1369, by decide +kernel, EFL64Table.valid1369⟩
private theorem row1370 : TableAt 1370 :=
  ⟨EFL64Table.anchors1370, EFL64Table.rows1370, by decide +kernel, EFL64Table.valid1370⟩
private theorem row1371 : TableAt 1371 :=
  ⟨EFL64Table.anchors1371, EFL64Table.rows1371, by decide +kernel, EFL64Table.valid1371⟩
private theorem row1372 : TableAt 1372 :=
  ⟨EFL64Table.anchors1372, EFL64Table.rows1372, by decide +kernel, EFL64Table.valid1372⟩
private theorem row1373 : TableAt 1373 :=
  ⟨EFL64Table.anchors1373, EFL64Table.rows1373, by decide +kernel, EFL64Table.valid1373⟩
private theorem row1374 : TableAt 1374 :=
  ⟨EFL64Table.anchors1374, EFL64Table.rows1374, by decide +kernel, EFL64Table.valid1374⟩
private theorem row1375 : TableAt 1375 :=
  ⟨EFL64Table.anchors1375, EFL64Table.rows1375, by decide +kernel, EFL64Table.valid1375⟩
private theorem row1376 : TableAt 1376 :=
  ⟨EFL64Table.anchors1376, EFL64Table.rows1376, by decide +kernel, EFL64Table.valid1376⟩
private theorem row1377 : TableAt 1377 :=
  ⟨EFL64Table.anchors1377, EFL64Table.rows1377, by decide +kernel, EFL64Table.valid1377⟩
private theorem row1378 : TableAt 1378 :=
  ⟨EFL64Table.anchors1378, EFL64Table.rows1378, by decide +kernel, EFL64Table.valid1378⟩
private theorem row1379 : TableAt 1379 :=
  ⟨EFL64Table.anchors1379, EFL64Table.rows1379, by decide +kernel, EFL64Table.valid1379⟩

theorem covered : CoversRange TableAt 1368 1380 := by
  refine fromOffset (Goal := TableAt) (lo := 1368) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1368
  · exact row1369
  · exact row1370
  · exact row1371
  · exact row1372
  · exact row1373
  · exact row1374
  · exact row1375
  · exact row1376
  · exact row1377
  · exact row1378
  · exact row1379

end EFL64Assembly.TableLink1368
