module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0480_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0480
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row480 : TableAt 480 :=
  ⟨EFL64Table.anchors480, EFL64Table.rows480, by decide +kernel, EFL64Table.valid480⟩
private theorem row481 : TableAt 481 :=
  ⟨EFL64Table.anchors481, EFL64Table.rows481, by decide +kernel, EFL64Table.valid481⟩
private theorem row482 : TableAt 482 :=
  ⟨EFL64Table.anchors482, EFL64Table.rows482, by decide +kernel, EFL64Table.valid482⟩
private theorem row483 : TableAt 483 :=
  ⟨EFL64Table.anchors483, EFL64Table.rows483, by decide +kernel, EFL64Table.valid483⟩
private theorem row484 : TableAt 484 :=
  ⟨EFL64Table.anchors484, EFL64Table.rows484, by decide +kernel, EFL64Table.valid484⟩
private theorem row485 : TableAt 485 :=
  ⟨EFL64Table.anchors485, EFL64Table.rows485, by decide +kernel, EFL64Table.valid485⟩
private theorem row486 : TableAt 486 :=
  ⟨EFL64Table.anchors486, EFL64Table.rows486, by decide +kernel, EFL64Table.valid486⟩
private theorem row487 : TableAt 487 :=
  ⟨EFL64Table.anchors487, EFL64Table.rows487, by decide +kernel, EFL64Table.valid487⟩
private theorem row488 : TableAt 488 :=
  ⟨EFL64Table.anchors488, EFL64Table.rows488, by decide +kernel, EFL64Table.valid488⟩
private theorem row489 : TableAt 489 :=
  ⟨EFL64Table.anchors489, EFL64Table.rows489, by decide +kernel, EFL64Table.valid489⟩
private theorem row490 : TableAt 490 :=
  ⟨EFL64Table.anchors490, EFL64Table.rows490, by decide +kernel, EFL64Table.valid490⟩
private theorem row491 : TableAt 491 :=
  ⟨EFL64Table.anchors491, EFL64Table.rows491, by decide +kernel, EFL64Table.valid491⟩

theorem covered : CoversRange TableAt 480 492 := by
  refine fromOffset (Goal := TableAt) (lo := 480) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row480
  · exact row481
  · exact row482
  · exact row483
  · exact row484
  · exact row485
  · exact row486
  · exact row487
  · exact row488
  · exact row489
  · exact row490
  · exact row491

end EFL64Assembly.TableLink0480
