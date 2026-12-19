module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0348_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0348
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row348 : TableAt 348 :=
  ⟨EFL64Table.anchors348, EFL64Table.rows348, by decide +kernel, EFL64Table.valid348⟩
private theorem row349 : TableAt 349 :=
  ⟨EFL64Table.anchors349, EFL64Table.rows349, by decide +kernel, EFL64Table.valid349⟩
private theorem row350 : TableAt 350 :=
  ⟨EFL64Table.anchors350, EFL64Table.rows350, by decide +kernel, EFL64Table.valid350⟩
private theorem row351 : TableAt 351 :=
  ⟨EFL64Table.anchors351, EFL64Table.rows351, by decide +kernel, EFL64Table.valid351⟩
private theorem row352 : TableAt 352 :=
  ⟨EFL64Table.anchors352, EFL64Table.rows352, by decide +kernel, EFL64Table.valid352⟩
private theorem row353 : TableAt 353 :=
  ⟨EFL64Table.anchors353, EFL64Table.rows353, by decide +kernel, EFL64Table.valid353⟩
private theorem row354 : TableAt 354 :=
  ⟨EFL64Table.anchors354, EFL64Table.rows354, by decide +kernel, EFL64Table.valid354⟩
private theorem row355 : TableAt 355 :=
  ⟨EFL64Table.anchors355, EFL64Table.rows355, by decide +kernel, EFL64Table.valid355⟩
private theorem row356 : TableAt 356 :=
  ⟨EFL64Table.anchors356, EFL64Table.rows356, by decide +kernel, EFL64Table.valid356⟩
private theorem row357 : TableAt 357 :=
  ⟨EFL64Table.anchors357, EFL64Table.rows357, by decide +kernel, EFL64Table.valid357⟩
private theorem row358 : TableAt 358 :=
  ⟨EFL64Table.anchors358, EFL64Table.rows358, by decide +kernel, EFL64Table.valid358⟩
private theorem row359 : TableAt 359 :=
  ⟨EFL64Table.anchors359, EFL64Table.rows359, by decide +kernel, EFL64Table.valid359⟩

theorem covered : CoversRange TableAt 348 360 := by
  refine fromOffset (Goal := TableAt) (lo := 348) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row348
  · exact row349
  · exact row350
  · exact row351
  · exact row352
  · exact row353
  · exact row354
  · exact row355
  · exact row356
  · exact row357
  · exact row358
  · exact row359

end EFL64Assembly.TableLink0348
