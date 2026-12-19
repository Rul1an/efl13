module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0324_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0324
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row324 : TableAt 324 :=
  ⟨EFL64Table.anchors324, EFL64Table.rows324, by decide +kernel, EFL64Table.valid324⟩
private theorem row325 : TableAt 325 :=
  ⟨EFL64Table.anchors325, EFL64Table.rows325, by decide +kernel, EFL64Table.valid325⟩
private theorem row326 : TableAt 326 :=
  ⟨EFL64Table.anchors326, EFL64Table.rows326, by decide +kernel, EFL64Table.valid326⟩
private theorem row327 : TableAt 327 :=
  ⟨EFL64Table.anchors327, EFL64Table.rows327, by decide +kernel, EFL64Table.valid327⟩
private theorem row328 : TableAt 328 :=
  ⟨EFL64Table.anchors328, EFL64Table.rows328, by decide +kernel, EFL64Table.valid328⟩
private theorem row329 : TableAt 329 :=
  ⟨EFL64Table.anchors329, EFL64Table.rows329, by decide +kernel, EFL64Table.valid329⟩
private theorem row330 : TableAt 330 :=
  ⟨EFL64Table.anchors330, EFL64Table.rows330, by decide +kernel, EFL64Table.valid330⟩
private theorem row331 : TableAt 331 :=
  ⟨EFL64Table.anchors331, EFL64Table.rows331, by decide +kernel, EFL64Table.valid331⟩
private theorem row332 : TableAt 332 :=
  ⟨EFL64Table.anchors332, EFL64Table.rows332, by decide +kernel, EFL64Table.valid332⟩
private theorem row333 : TableAt 333 :=
  ⟨EFL64Table.anchors333, EFL64Table.rows333, by decide +kernel, EFL64Table.valid333⟩
private theorem row334 : TableAt 334 :=
  ⟨EFL64Table.anchors334, EFL64Table.rows334, by decide +kernel, EFL64Table.valid334⟩
private theorem row335 : TableAt 335 :=
  ⟨EFL64Table.anchors335, EFL64Table.rows335, by decide +kernel, EFL64Table.valid335⟩

theorem covered : CoversRange TableAt 324 336 := by
  refine fromOffset (Goal := TableAt) (lo := 324) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row324
  · exact row325
  · exact row326
  · exact row327
  · exact row328
  · exact row329
  · exact row330
  · exact row331
  · exact row332
  · exact row333
  · exact row334
  · exact row335

end EFL64Assembly.TableLink0324
