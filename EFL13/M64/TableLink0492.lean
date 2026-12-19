module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0492_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0492
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row492 : TableAt 492 :=
  ⟨EFL64Table.anchors492, EFL64Table.rows492, by decide +kernel, EFL64Table.valid492⟩
private theorem row493 : TableAt 493 :=
  ⟨EFL64Table.anchors493, EFL64Table.rows493, by decide +kernel, EFL64Table.valid493⟩
private theorem row494 : TableAt 494 :=
  ⟨EFL64Table.anchors494, EFL64Table.rows494, by decide +kernel, EFL64Table.valid494⟩
private theorem row495 : TableAt 495 :=
  ⟨EFL64Table.anchors495, EFL64Table.rows495, by decide +kernel, EFL64Table.valid495⟩
private theorem row496 : TableAt 496 :=
  ⟨EFL64Table.anchors496, EFL64Table.rows496, by decide +kernel, EFL64Table.valid496⟩
private theorem row497 : TableAt 497 :=
  ⟨EFL64Table.anchors497, EFL64Table.rows497, by decide +kernel, EFL64Table.valid497⟩
private theorem row498 : TableAt 498 :=
  ⟨EFL64Table.anchors498, EFL64Table.rows498, by decide +kernel, EFL64Table.valid498⟩
private theorem row499 : TableAt 499 :=
  ⟨EFL64Table.anchors499, EFL64Table.rows499, by decide +kernel, EFL64Table.valid499⟩
private theorem row500 : TableAt 500 :=
  ⟨EFL64Table.anchors500, EFL64Table.rows500, by decide +kernel, EFL64Table.valid500⟩
private theorem row501 : TableAt 501 :=
  ⟨EFL64Table.anchors501, EFL64Table.rows501, by decide +kernel, EFL64Table.valid501⟩
private theorem row502 : TableAt 502 :=
  ⟨EFL64Table.anchors502, EFL64Table.rows502, by decide +kernel, EFL64Table.valid502⟩
private theorem row503 : TableAt 503 :=
  ⟨EFL64Table.anchors503, EFL64Table.rows503, by decide +kernel, EFL64Table.valid503⟩

theorem covered : CoversRange TableAt 492 504 := by
  refine fromOffset (Goal := TableAt) (lo := 492) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row492
  · exact row493
  · exact row494
  · exact row495
  · exact row496
  · exact row497
  · exact row498
  · exact row499
  · exact row500
  · exact row501
  · exact row502
  · exact row503

end EFL64Assembly.TableLink0492
