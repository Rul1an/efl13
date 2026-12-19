module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0276_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0276
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row276 : TableAt 276 :=
  ⟨EFL64Table.anchors276, EFL64Table.rows276, by decide +kernel, EFL64Table.valid276⟩
private theorem row277 : TableAt 277 :=
  ⟨EFL64Table.anchors277, EFL64Table.rows277, by decide +kernel, EFL64Table.valid277⟩
private theorem row278 : TableAt 278 :=
  ⟨EFL64Table.anchors278, EFL64Table.rows278, by decide +kernel, EFL64Table.valid278⟩
private theorem row279 : TableAt 279 :=
  ⟨EFL64Table.anchors279, EFL64Table.rows279, by decide +kernel, EFL64Table.valid279⟩
private theorem row280 : TableAt 280 :=
  ⟨EFL64Table.anchors280, EFL64Table.rows280, by decide +kernel, EFL64Table.valid280⟩
private theorem row281 : TableAt 281 :=
  ⟨EFL64Table.anchors281, EFL64Table.rows281, by decide +kernel, EFL64Table.valid281⟩
private theorem row282 : TableAt 282 :=
  ⟨EFL64Table.anchors282, EFL64Table.rows282, by decide +kernel, EFL64Table.valid282⟩
private theorem row283 : TableAt 283 :=
  ⟨EFL64Table.anchors283, EFL64Table.rows283, by decide +kernel, EFL64Table.valid283⟩
private theorem row284 : TableAt 284 :=
  ⟨EFL64Table.anchors284, EFL64Table.rows284, by decide +kernel, EFL64Table.valid284⟩
private theorem row285 : TableAt 285 :=
  ⟨EFL64Table.anchors285, EFL64Table.rows285, by decide +kernel, EFL64Table.valid285⟩
private theorem row286 : TableAt 286 :=
  ⟨EFL64Table.anchors286, EFL64Table.rows286, by decide +kernel, EFL64Table.valid286⟩
private theorem row287 : TableAt 287 :=
  ⟨EFL64Table.anchors287, EFL64Table.rows287, by decide +kernel, EFL64Table.valid287⟩

theorem covered : CoversRange TableAt 276 288 := by
  refine fromOffset (Goal := TableAt) (lo := 276) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row276
  · exact row277
  · exact row278
  · exact row279
  · exact row280
  · exact row281
  · exact row282
  · exact row283
  · exact row284
  · exact row285
  · exact row286
  · exact row287

end EFL64Assembly.TableLink0276
