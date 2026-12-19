module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1320_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1320
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1320 : TableAt 1320 :=
  ⟨EFL64Table.anchors1320, EFL64Table.rows1320, by decide +kernel, EFL64Table.valid1320⟩
private theorem row1321 : TableAt 1321 :=
  ⟨EFL64Table.anchors1321, EFL64Table.rows1321, by decide +kernel, EFL64Table.valid1321⟩
private theorem row1322 : TableAt 1322 :=
  ⟨EFL64Table.anchors1322, EFL64Table.rows1322, by decide +kernel, EFL64Table.valid1322⟩
private theorem row1323 : TableAt 1323 :=
  ⟨EFL64Table.anchors1323, EFL64Table.rows1323, by decide +kernel, EFL64Table.valid1323⟩
private theorem row1324 : TableAt 1324 :=
  ⟨EFL64Table.anchors1324, EFL64Table.rows1324, by decide +kernel, EFL64Table.valid1324⟩
private theorem row1325 : TableAt 1325 :=
  ⟨EFL64Table.anchors1325, EFL64Table.rows1325, by decide +kernel, EFL64Table.valid1325⟩
private theorem row1326 : TableAt 1326 :=
  ⟨EFL64Table.anchors1326, EFL64Table.rows1326, by decide +kernel, EFL64Table.valid1326⟩
private theorem row1327 : TableAt 1327 :=
  ⟨EFL64Table.anchors1327, EFL64Table.rows1327, by decide +kernel, EFL64Table.valid1327⟩
private theorem row1328 : TableAt 1328 :=
  ⟨EFL64Table.anchors1328, EFL64Table.rows1328, by decide +kernel, EFL64Table.valid1328⟩
private theorem row1329 : TableAt 1329 :=
  ⟨EFL64Table.anchors1329, EFL64Table.rows1329, by decide +kernel, EFL64Table.valid1329⟩
private theorem row1330 : TableAt 1330 :=
  ⟨EFL64Table.anchors1330, EFL64Table.rows1330, by decide +kernel, EFL64Table.valid1330⟩
private theorem row1331 : TableAt 1331 :=
  ⟨EFL64Table.anchors1331, EFL64Table.rows1331, by decide +kernel, EFL64Table.valid1331⟩

theorem covered : CoversRange TableAt 1320 1332 := by
  refine fromOffset (Goal := TableAt) (lo := 1320) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1320
  · exact row1321
  · exact row1322
  · exact row1323
  · exact row1324
  · exact row1325
  · exact row1326
  · exact row1327
  · exact row1328
  · exact row1329
  · exact row1330
  · exact row1331

end EFL64Assembly.TableLink1320
