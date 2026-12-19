module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1404_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1404
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1404 : TableAt 1404 :=
  ⟨EFL64Table.anchors1404, EFL64Table.rows1404, by decide +kernel, EFL64Table.valid1404⟩
private theorem row1405 : TableAt 1405 :=
  ⟨EFL64Table.anchors1405, EFL64Table.rows1405, by decide +kernel, EFL64Table.valid1405⟩
private theorem row1406 : TableAt 1406 :=
  ⟨EFL64Table.anchors1406, EFL64Table.rows1406, by decide +kernel, EFL64Table.valid1406⟩
private theorem row1407 : TableAt 1407 :=
  ⟨EFL64Table.anchors1407, EFL64Table.rows1407, by decide +kernel, EFL64Table.valid1407⟩
private theorem row1408 : TableAt 1408 :=
  ⟨EFL64Table.anchors1408, EFL64Table.rows1408, by decide +kernel, EFL64Table.valid1408⟩
private theorem row1409 : TableAt 1409 :=
  ⟨EFL64Table.anchors1409, EFL64Table.rows1409, by decide +kernel, EFL64Table.valid1409⟩
private theorem row1410 : TableAt 1410 :=
  ⟨EFL64Table.anchors1410, EFL64Table.rows1410, by decide +kernel, EFL64Table.valid1410⟩
private theorem row1411 : TableAt 1411 :=
  ⟨EFL64Table.anchors1411, EFL64Table.rows1411, by decide +kernel, EFL64Table.valid1411⟩
private theorem row1412 : TableAt 1412 :=
  ⟨EFL64Table.anchors1412, EFL64Table.rows1412, by decide +kernel, EFL64Table.valid1412⟩
private theorem row1413 : TableAt 1413 :=
  ⟨EFL64Table.anchors1413, EFL64Table.rows1413, by decide +kernel, EFL64Table.valid1413⟩
private theorem row1414 : TableAt 1414 :=
  ⟨EFL64Table.anchors1414, EFL64Table.rows1414, by decide +kernel, EFL64Table.valid1414⟩
private theorem row1415 : TableAt 1415 :=
  ⟨EFL64Table.anchors1415, EFL64Table.rows1415, by decide +kernel, EFL64Table.valid1415⟩

theorem covered : CoversRange TableAt 1404 1416 := by
  refine fromOffset (Goal := TableAt) (lo := 1404) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1404
  · exact row1405
  · exact row1406
  · exact row1407
  · exact row1408
  · exact row1409
  · exact row1410
  · exact row1411
  · exact row1412
  · exact row1413
  · exact row1414
  · exact row1415

end EFL64Assembly.TableLink1404
