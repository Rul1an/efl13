module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1236_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1236
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1236 : TableAt 1236 :=
  ⟨EFL64Table.anchors1236, EFL64Table.rows1236, by decide +kernel, EFL64Table.valid1236⟩
private theorem row1237 : TableAt 1237 :=
  ⟨EFL64Table.anchors1237, EFL64Table.rows1237, by decide +kernel, EFL64Table.valid1237⟩
private theorem row1238 : TableAt 1238 :=
  ⟨EFL64Table.anchors1238, EFL64Table.rows1238, by decide +kernel, EFL64Table.valid1238⟩
private theorem row1239 : TableAt 1239 :=
  ⟨EFL64Table.anchors1239, EFL64Table.rows1239, by decide +kernel, EFL64Table.valid1239⟩
private theorem row1240 : TableAt 1240 :=
  ⟨EFL64Table.anchors1240, EFL64Table.rows1240, by decide +kernel, EFL64Table.valid1240⟩
private theorem row1241 : TableAt 1241 :=
  ⟨EFL64Table.anchors1241, EFL64Table.rows1241, by decide +kernel, EFL64Table.valid1241⟩
private theorem row1242 : TableAt 1242 :=
  ⟨EFL64Table.anchors1242, EFL64Table.rows1242, by decide +kernel, EFL64Table.valid1242⟩
private theorem row1243 : TableAt 1243 :=
  ⟨EFL64Table.anchors1243, EFL64Table.rows1243, by decide +kernel, EFL64Table.valid1243⟩
private theorem row1244 : TableAt 1244 :=
  ⟨EFL64Table.anchors1244, EFL64Table.rows1244, by decide +kernel, EFL64Table.valid1244⟩
private theorem row1245 : TableAt 1245 :=
  ⟨EFL64Table.anchors1245, EFL64Table.rows1245, by decide +kernel, EFL64Table.valid1245⟩
private theorem row1246 : TableAt 1246 :=
  ⟨EFL64Table.anchors1246, EFL64Table.rows1246, by decide +kernel, EFL64Table.valid1246⟩
private theorem row1247 : TableAt 1247 :=
  ⟨EFL64Table.anchors1247, EFL64Table.rows1247, by decide +kernel, EFL64Table.valid1247⟩

theorem covered : CoversRange TableAt 1236 1248 := by
  refine fromOffset (Goal := TableAt) (lo := 1236) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1236
  · exact row1237
  · exact row1238
  · exact row1239
  · exact row1240
  · exact row1241
  · exact row1242
  · exact row1243
  · exact row1244
  · exact row1245
  · exact row1246
  · exact row1247

end EFL64Assembly.TableLink1236
