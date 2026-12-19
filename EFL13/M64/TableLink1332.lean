module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1332_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1332
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1332 : TableAt 1332 :=
  ⟨EFL64Table.anchors1332, EFL64Table.rows1332, by decide +kernel, EFL64Table.valid1332⟩
private theorem row1333 : TableAt 1333 :=
  ⟨EFL64Table.anchors1333, EFL64Table.rows1333, by decide +kernel, EFL64Table.valid1333⟩
private theorem row1334 : TableAt 1334 :=
  ⟨EFL64Table.anchors1334, EFL64Table.rows1334, by decide +kernel, EFL64Table.valid1334⟩
private theorem row1335 : TableAt 1335 :=
  ⟨EFL64Table.anchors1335, EFL64Table.rows1335, by decide +kernel, EFL64Table.valid1335⟩
private theorem row1336 : TableAt 1336 :=
  ⟨EFL64Table.anchors1336, EFL64Table.rows1336, by decide +kernel, EFL64Table.valid1336⟩
private theorem row1337 : TableAt 1337 :=
  ⟨EFL64Table.anchors1337, EFL64Table.rows1337, by decide +kernel, EFL64Table.valid1337⟩
private theorem row1338 : TableAt 1338 :=
  ⟨EFL64Table.anchors1338, EFL64Table.rows1338, by decide +kernel, EFL64Table.valid1338⟩
private theorem row1339 : TableAt 1339 :=
  ⟨EFL64Table.anchors1339, EFL64Table.rows1339, by decide +kernel, EFL64Table.valid1339⟩
private theorem row1340 : TableAt 1340 :=
  ⟨EFL64Table.anchors1340, EFL64Table.rows1340, by decide +kernel, EFL64Table.valid1340⟩
private theorem row1341 : TableAt 1341 :=
  ⟨EFL64Table.anchors1341, EFL64Table.rows1341, by decide +kernel, EFL64Table.valid1341⟩
private theorem row1342 : TableAt 1342 :=
  ⟨EFL64Table.anchors1342, EFL64Table.rows1342, by decide +kernel, EFL64Table.valid1342⟩
private theorem row1343 : TableAt 1343 :=
  ⟨EFL64Table.anchors1343, EFL64Table.rows1343, by decide +kernel, EFL64Table.valid1343⟩

theorem covered : CoversRange TableAt 1332 1344 := by
  refine fromOffset (Goal := TableAt) (lo := 1332) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1332
  · exact row1333
  · exact row1334
  · exact row1335
  · exact row1336
  · exact row1337
  · exact row1338
  · exact row1339
  · exact row1340
  · exact row1341
  · exact row1342
  · exact row1343

end EFL64Assembly.TableLink1332
