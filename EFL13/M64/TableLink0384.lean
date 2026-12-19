module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0384_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0384
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row384 : TableAt 384 :=
  ⟨EFL64Table.anchors384, EFL64Table.rows384, by decide +kernel, EFL64Table.valid384⟩
private theorem row385 : TableAt 385 :=
  ⟨EFL64Table.anchors385, EFL64Table.rows385, by decide +kernel, EFL64Table.valid385⟩
private theorem row386 : TableAt 386 :=
  ⟨EFL64Table.anchors386, EFL64Table.rows386, by decide +kernel, EFL64Table.valid386⟩
private theorem row387 : TableAt 387 :=
  ⟨EFL64Table.anchors387, EFL64Table.rows387, by decide +kernel, EFL64Table.valid387⟩
private theorem row388 : TableAt 388 :=
  ⟨EFL64Table.anchors388, EFL64Table.rows388, by decide +kernel, EFL64Table.valid388⟩
private theorem row389 : TableAt 389 :=
  ⟨EFL64Table.anchors389, EFL64Table.rows389, by decide +kernel, EFL64Table.valid389⟩
private theorem row390 : TableAt 390 :=
  ⟨EFL64Table.anchors390, EFL64Table.rows390, by decide +kernel, EFL64Table.valid390⟩
private theorem row391 : TableAt 391 :=
  ⟨EFL64Table.anchors391, EFL64Table.rows391, by decide +kernel, EFL64Table.valid391⟩
private theorem row392 : TableAt 392 :=
  ⟨EFL64Table.anchors392, EFL64Table.rows392, by decide +kernel, EFL64Table.valid392⟩
private theorem row393 : TableAt 393 :=
  ⟨EFL64Table.anchors393, EFL64Table.rows393, by decide +kernel, EFL64Table.valid393⟩
private theorem row394 : TableAt 394 :=
  ⟨EFL64Table.anchors394, EFL64Table.rows394, by decide +kernel, EFL64Table.valid394⟩
private theorem row395 : TableAt 395 :=
  ⟨EFL64Table.anchors395, EFL64Table.rows395, by decide +kernel, EFL64Table.valid395⟩

theorem covered : CoversRange TableAt 384 396 := by
  refine fromOffset (Goal := TableAt) (lo := 384) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row384
  · exact row385
  · exact row386
  · exact row387
  · exact row388
  · exact row389
  · exact row390
  · exact row391
  · exact row392
  · exact row393
  · exact row394
  · exact row395

end EFL64Assembly.TableLink0384
