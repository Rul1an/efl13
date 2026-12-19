module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1308_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1308
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1308 : TableAt 1308 :=
  ⟨EFL64Table.anchors1308, EFL64Table.rows1308, by decide +kernel, EFL64Table.valid1308⟩
private theorem row1309 : TableAt 1309 :=
  ⟨EFL64Table.anchors1309, EFL64Table.rows1309, by decide +kernel, EFL64Table.valid1309⟩
private theorem row1310 : TableAt 1310 :=
  ⟨EFL64Table.anchors1310, EFL64Table.rows1310, by decide +kernel, EFL64Table.valid1310⟩
private theorem row1311 : TableAt 1311 :=
  ⟨EFL64Table.anchors1311, EFL64Table.rows1311, by decide +kernel, EFL64Table.valid1311⟩
private theorem row1312 : TableAt 1312 :=
  ⟨EFL64Table.anchors1312, EFL64Table.rows1312, by decide +kernel, EFL64Table.valid1312⟩
private theorem row1313 : TableAt 1313 :=
  ⟨EFL64Table.anchors1313, EFL64Table.rows1313, by decide +kernel, EFL64Table.valid1313⟩
private theorem row1314 : TableAt 1314 :=
  ⟨EFL64Table.anchors1314, EFL64Table.rows1314, by decide +kernel, EFL64Table.valid1314⟩
private theorem row1315 : TableAt 1315 :=
  ⟨EFL64Table.anchors1315, EFL64Table.rows1315, by decide +kernel, EFL64Table.valid1315⟩
private theorem row1316 : TableAt 1316 :=
  ⟨EFL64Table.anchors1316, EFL64Table.rows1316, by decide +kernel, EFL64Table.valid1316⟩
private theorem row1317 : TableAt 1317 :=
  ⟨EFL64Table.anchors1317, EFL64Table.rows1317, by decide +kernel, EFL64Table.valid1317⟩
private theorem row1318 : TableAt 1318 :=
  ⟨EFL64Table.anchors1318, EFL64Table.rows1318, by decide +kernel, EFL64Table.valid1318⟩
private theorem row1319 : TableAt 1319 :=
  ⟨EFL64Table.anchors1319, EFL64Table.rows1319, by decide +kernel, EFL64Table.valid1319⟩

theorem covered : CoversRange TableAt 1308 1320 := by
  refine fromOffset (Goal := TableAt) (lo := 1308) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1308
  · exact row1309
  · exact row1310
  · exact row1311
  · exact row1312
  · exact row1313
  · exact row1314
  · exact row1315
  · exact row1316
  · exact row1317
  · exact row1318
  · exact row1319

end EFL64Assembly.TableLink1308
