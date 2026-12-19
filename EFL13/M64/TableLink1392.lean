module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1392_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1392
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1392 : TableAt 1392 :=
  ⟨EFL64Table.anchors1392, EFL64Table.rows1392, by decide +kernel, EFL64Table.valid1392⟩
private theorem row1393 : TableAt 1393 :=
  ⟨EFL64Table.anchors1393, EFL64Table.rows1393, by decide +kernel, EFL64Table.valid1393⟩
private theorem row1394 : TableAt 1394 :=
  ⟨EFL64Table.anchors1394, EFL64Table.rows1394, by decide +kernel, EFL64Table.valid1394⟩
private theorem row1395 : TableAt 1395 :=
  ⟨EFL64Table.anchors1395, EFL64Table.rows1395, by decide +kernel, EFL64Table.valid1395⟩
private theorem row1396 : TableAt 1396 :=
  ⟨EFL64Table.anchors1396, EFL64Table.rows1396, by decide +kernel, EFL64Table.valid1396⟩
private theorem row1397 : TableAt 1397 :=
  ⟨EFL64Table.anchors1397, EFL64Table.rows1397, by decide +kernel, EFL64Table.valid1397⟩
private theorem row1398 : TableAt 1398 :=
  ⟨EFL64Table.anchors1398, EFL64Table.rows1398, by decide +kernel, EFL64Table.valid1398⟩
private theorem row1399 : TableAt 1399 :=
  ⟨EFL64Table.anchors1399, EFL64Table.rows1399, by decide +kernel, EFL64Table.valid1399⟩
private theorem row1400 : TableAt 1400 :=
  ⟨EFL64Table.anchors1400, EFL64Table.rows1400, by decide +kernel, EFL64Table.valid1400⟩
private theorem row1401 : TableAt 1401 :=
  ⟨EFL64Table.anchors1401, EFL64Table.rows1401, by decide +kernel, EFL64Table.valid1401⟩
private theorem row1402 : TableAt 1402 :=
  ⟨EFL64Table.anchors1402, EFL64Table.rows1402, by decide +kernel, EFL64Table.valid1402⟩
private theorem row1403 : TableAt 1403 :=
  ⟨EFL64Table.anchors1403, EFL64Table.rows1403, by decide +kernel, EFL64Table.valid1403⟩

theorem covered : CoversRange TableAt 1392 1404 := by
  refine fromOffset (Goal := TableAt) (lo := 1392) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1392
  · exact row1393
  · exact row1394
  · exact row1395
  · exact row1396
  · exact row1397
  · exact row1398
  · exact row1399
  · exact row1400
  · exact row1401
  · exact row1402
  · exact row1403

end EFL64Assembly.TableLink1392
