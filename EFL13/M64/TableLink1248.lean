module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1248_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1248
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1248 : TableAt 1248 :=
  ⟨EFL64Table.anchors1248, EFL64Table.rows1248, by decide +kernel, EFL64Table.valid1248⟩
private theorem row1249 : TableAt 1249 :=
  ⟨EFL64Table.anchors1249, EFL64Table.rows1249, by decide +kernel, EFL64Table.valid1249⟩
private theorem row1250 : TableAt 1250 :=
  ⟨EFL64Table.anchors1250, EFL64Table.rows1250, by decide +kernel, EFL64Table.valid1250⟩
private theorem row1251 : TableAt 1251 :=
  ⟨EFL64Table.anchors1251, EFL64Table.rows1251, by decide +kernel, EFL64Table.valid1251⟩
private theorem row1252 : TableAt 1252 :=
  ⟨EFL64Table.anchors1252, EFL64Table.rows1252, by decide +kernel, EFL64Table.valid1252⟩
private theorem row1253 : TableAt 1253 :=
  ⟨EFL64Table.anchors1253, EFL64Table.rows1253, by decide +kernel, EFL64Table.valid1253⟩
private theorem row1254 : TableAt 1254 :=
  ⟨EFL64Table.anchors1254, EFL64Table.rows1254, by decide +kernel, EFL64Table.valid1254⟩
private theorem row1255 : TableAt 1255 :=
  ⟨EFL64Table.anchors1255, EFL64Table.rows1255, by decide +kernel, EFL64Table.valid1255⟩
private theorem row1256 : TableAt 1256 :=
  ⟨EFL64Table.anchors1256, EFL64Table.rows1256, by decide +kernel, EFL64Table.valid1256⟩
private theorem row1257 : TableAt 1257 :=
  ⟨EFL64Table.anchors1257, EFL64Table.rows1257, by decide +kernel, EFL64Table.valid1257⟩
private theorem row1258 : TableAt 1258 :=
  ⟨EFL64Table.anchors1258, EFL64Table.rows1258, by decide +kernel, EFL64Table.valid1258⟩
private theorem row1259 : TableAt 1259 :=
  ⟨EFL64Table.anchors1259, EFL64Table.rows1259, by decide +kernel, EFL64Table.valid1259⟩

theorem covered : CoversRange TableAt 1248 1260 := by
  refine fromOffset (Goal := TableAt) (lo := 1248) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1248
  · exact row1249
  · exact row1250
  · exact row1251
  · exact row1252
  · exact row1253
  · exact row1254
  · exact row1255
  · exact row1256
  · exact row1257
  · exact row1258
  · exact row1259

end EFL64Assembly.TableLink1248
