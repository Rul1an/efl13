module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1200_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1200
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1200 : TableAt 1200 :=
  ⟨EFL64Table.anchors1200, EFL64Table.rows1200, by decide +kernel, EFL64Table.valid1200⟩
private theorem row1201 : TableAt 1201 :=
  ⟨EFL64Table.anchors1201, EFL64Table.rows1201, by decide +kernel, EFL64Table.valid1201⟩
private theorem row1202 : TableAt 1202 :=
  ⟨EFL64Table.anchors1202, EFL64Table.rows1202, by decide +kernel, EFL64Table.valid1202⟩
private theorem row1203 : TableAt 1203 :=
  ⟨EFL64Table.anchors1203, EFL64Table.rows1203, by decide +kernel, EFL64Table.valid1203⟩
private theorem row1204 : TableAt 1204 :=
  ⟨EFL64Table.anchors1204, EFL64Table.rows1204, by decide +kernel, EFL64Table.valid1204⟩
private theorem row1205 : TableAt 1205 :=
  ⟨EFL64Table.anchors1205, EFL64Table.rows1205, by decide +kernel, EFL64Table.valid1205⟩
private theorem row1206 : TableAt 1206 :=
  ⟨EFL64Table.anchors1206, EFL64Table.rows1206, by decide +kernel, EFL64Table.valid1206⟩
private theorem row1207 : TableAt 1207 :=
  ⟨EFL64Table.anchors1207, EFL64Table.rows1207, by decide +kernel, EFL64Table.valid1207⟩
private theorem row1208 : TableAt 1208 :=
  ⟨EFL64Table.anchors1208, EFL64Table.rows1208, by decide +kernel, EFL64Table.valid1208⟩
private theorem row1209 : TableAt 1209 :=
  ⟨EFL64Table.anchors1209, EFL64Table.rows1209, by decide +kernel, EFL64Table.valid1209⟩
private theorem row1210 : TableAt 1210 :=
  ⟨EFL64Table.anchors1210, EFL64Table.rows1210, by decide +kernel, EFL64Table.valid1210⟩
private theorem row1211 : TableAt 1211 :=
  ⟨EFL64Table.anchors1211, EFL64Table.rows1211, by decide +kernel, EFL64Table.valid1211⟩

theorem covered : CoversRange TableAt 1200 1212 := by
  refine fromOffset (Goal := TableAt) (lo := 1200) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1200
  · exact row1201
  · exact row1202
  · exact row1203
  · exact row1204
  · exact row1205
  · exact row1206
  · exact row1207
  · exact row1208
  · exact row1209
  · exact row1210
  · exact row1211

end EFL64Assembly.TableLink1200
