module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0336_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0336
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row336 : TableAt 336 :=
  ⟨EFL64Table.anchors336, EFL64Table.rows336, by decide +kernel, EFL64Table.valid336⟩
private theorem row337 : TableAt 337 :=
  ⟨EFL64Table.anchors337, EFL64Table.rows337, by decide +kernel, EFL64Table.valid337⟩
private theorem row338 : TableAt 338 :=
  ⟨EFL64Table.anchors338, EFL64Table.rows338, by decide +kernel, EFL64Table.valid338⟩
private theorem row339 : TableAt 339 :=
  ⟨EFL64Table.anchors339, EFL64Table.rows339, by decide +kernel, EFL64Table.valid339⟩
private theorem row340 : TableAt 340 :=
  ⟨EFL64Table.anchors340, EFL64Table.rows340, by decide +kernel, EFL64Table.valid340⟩
private theorem row341 : TableAt 341 :=
  ⟨EFL64Table.anchors341, EFL64Table.rows341, by decide +kernel, EFL64Table.valid341⟩
private theorem row342 : TableAt 342 :=
  ⟨EFL64Table.anchors342, EFL64Table.rows342, by decide +kernel, EFL64Table.valid342⟩
private theorem row343 : TableAt 343 :=
  ⟨EFL64Table.anchors343, EFL64Table.rows343, by decide +kernel, EFL64Table.valid343⟩
private theorem row344 : TableAt 344 :=
  ⟨EFL64Table.anchors344, EFL64Table.rows344, by decide +kernel, EFL64Table.valid344⟩
private theorem row345 : TableAt 345 :=
  ⟨EFL64Table.anchors345, EFL64Table.rows345, by decide +kernel, EFL64Table.valid345⟩
private theorem row346 : TableAt 346 :=
  ⟨EFL64Table.anchors346, EFL64Table.rows346, by decide +kernel, EFL64Table.valid346⟩
private theorem row347 : TableAt 347 :=
  ⟨EFL64Table.anchors347, EFL64Table.rows347, by decide +kernel, EFL64Table.valid347⟩

theorem covered : CoversRange TableAt 336 348 := by
  refine fromOffset (Goal := TableAt) (lo := 336) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row336
  · exact row337
  · exact row338
  · exact row339
  · exact row340
  · exact row341
  · exact row342
  · exact row343
  · exact row344
  · exact row345
  · exact row346
  · exact row347

end EFL64Assembly.TableLink0336
