module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0444_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0444
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row444 : TableAt 444 :=
  ⟨EFL64Table.anchors444, EFL64Table.rows444, by decide +kernel, EFL64Table.valid444⟩
private theorem row445 : TableAt 445 :=
  ⟨EFL64Table.anchors445, EFL64Table.rows445, by decide +kernel, EFL64Table.valid445⟩
private theorem row446 : TableAt 446 :=
  ⟨EFL64Table.anchors446, EFL64Table.rows446, by decide +kernel, EFL64Table.valid446⟩
private theorem row447 : TableAt 447 :=
  ⟨EFL64Table.anchors447, EFL64Table.rows447, by decide +kernel, EFL64Table.valid447⟩
private theorem row448 : TableAt 448 :=
  ⟨EFL64Table.anchors448, EFL64Table.rows448, by decide +kernel, EFL64Table.valid448⟩
private theorem row449 : TableAt 449 :=
  ⟨EFL64Table.anchors449, EFL64Table.rows449, by decide +kernel, EFL64Table.valid449⟩
private theorem row450 : TableAt 450 :=
  ⟨EFL64Table.anchors450, EFL64Table.rows450, by decide +kernel, EFL64Table.valid450⟩
private theorem row451 : TableAt 451 :=
  ⟨EFL64Table.anchors451, EFL64Table.rows451, by decide +kernel, EFL64Table.valid451⟩
private theorem row452 : TableAt 452 :=
  ⟨EFL64Table.anchors452, EFL64Table.rows452, by decide +kernel, EFL64Table.valid452⟩
private theorem row453 : TableAt 453 :=
  ⟨EFL64Table.anchors453, EFL64Table.rows453, by decide +kernel, EFL64Table.valid453⟩
private theorem row454 : TableAt 454 :=
  ⟨EFL64Table.anchors454, EFL64Table.rows454, by decide +kernel, EFL64Table.valid454⟩
private theorem row455 : TableAt 455 :=
  ⟨EFL64Table.anchors455, EFL64Table.rows455, by decide +kernel, EFL64Table.valid455⟩

theorem covered : CoversRange TableAt 444 456 := by
  refine fromOffset (Goal := TableAt) (lo := 444) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row444
  · exact row445
  · exact row446
  · exact row447
  · exact row448
  · exact row449
  · exact row450
  · exact row451
  · exact row452
  · exact row453
  · exact row454
  · exact row455

end EFL64Assembly.TableLink0444
