module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1224_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1224
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1224 : TableAt 1224 :=
  ⟨EFL64Table.anchors1224, EFL64Table.rows1224, by decide +kernel, EFL64Table.valid1224⟩
private theorem row1225 : TableAt 1225 :=
  ⟨EFL64Table.anchors1225, EFL64Table.rows1225, by decide +kernel, EFL64Table.valid1225⟩
private theorem row1226 : TableAt 1226 :=
  ⟨EFL64Table.anchors1226, EFL64Table.rows1226, by decide +kernel, EFL64Table.valid1226⟩
private theorem row1227 : TableAt 1227 :=
  ⟨EFL64Table.anchors1227, EFL64Table.rows1227, by decide +kernel, EFL64Table.valid1227⟩
private theorem row1228 : TableAt 1228 :=
  ⟨EFL64Table.anchors1228, EFL64Table.rows1228, by decide +kernel, EFL64Table.valid1228⟩
private theorem row1229 : TableAt 1229 :=
  ⟨EFL64Table.anchors1229, EFL64Table.rows1229, by decide +kernel, EFL64Table.valid1229⟩
private theorem row1230 : TableAt 1230 :=
  ⟨EFL64Table.anchors1230, EFL64Table.rows1230, by decide +kernel, EFL64Table.valid1230⟩
private theorem row1231 : TableAt 1231 :=
  ⟨EFL64Table.anchors1231, EFL64Table.rows1231, by decide +kernel, EFL64Table.valid1231⟩
private theorem row1232 : TableAt 1232 :=
  ⟨EFL64Table.anchors1232, EFL64Table.rows1232, by decide +kernel, EFL64Table.valid1232⟩
private theorem row1233 : TableAt 1233 :=
  ⟨EFL64Table.anchors1233, EFL64Table.rows1233, by decide +kernel, EFL64Table.valid1233⟩
private theorem row1234 : TableAt 1234 :=
  ⟨EFL64Table.anchors1234, EFL64Table.rows1234, by decide +kernel, EFL64Table.valid1234⟩
private theorem row1235 : TableAt 1235 :=
  ⟨EFL64Table.anchors1235, EFL64Table.rows1235, by decide +kernel, EFL64Table.valid1235⟩

theorem covered : CoversRange TableAt 1224 1236 := by
  refine fromOffset (Goal := TableAt) (lo := 1224) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1224
  · exact row1225
  · exact row1226
  · exact row1227
  · exact row1228
  · exact row1229
  · exact row1230
  · exact row1231
  · exact row1232
  · exact row1233
  · exact row1234
  · exact row1235

end EFL64Assembly.TableLink1224
