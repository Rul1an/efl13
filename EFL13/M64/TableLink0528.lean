module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0528_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0528
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row528 : TableAt 528 :=
  ⟨EFL64Table.anchors528, EFL64Table.rows528, by decide +kernel, EFL64Table.valid528⟩
private theorem row529 : TableAt 529 :=
  ⟨EFL64Table.anchors529, EFL64Table.rows529, by decide +kernel, EFL64Table.valid529⟩
private theorem row530 : TableAt 530 :=
  ⟨EFL64Table.anchors530, EFL64Table.rows530, by decide +kernel, EFL64Table.valid530⟩
private theorem row531 : TableAt 531 :=
  ⟨EFL64Table.anchors531, EFL64Table.rows531, by decide +kernel, EFL64Table.valid531⟩
private theorem row532 : TableAt 532 :=
  ⟨EFL64Table.anchors532, EFL64Table.rows532, by decide +kernel, EFL64Table.valid532⟩
private theorem row533 : TableAt 533 :=
  ⟨EFL64Table.anchors533, EFL64Table.rows533, by decide +kernel, EFL64Table.valid533⟩
private theorem row534 : TableAt 534 :=
  ⟨EFL64Table.anchors534, EFL64Table.rows534, by decide +kernel, EFL64Table.valid534⟩
private theorem row535 : TableAt 535 :=
  ⟨EFL64Table.anchors535, EFL64Table.rows535, by decide +kernel, EFL64Table.valid535⟩
private theorem row536 : TableAt 536 :=
  ⟨EFL64Table.anchors536, EFL64Table.rows536, by decide +kernel, EFL64Table.valid536⟩
private theorem row537 : TableAt 537 :=
  ⟨EFL64Table.anchors537, EFL64Table.rows537, by decide +kernel, EFL64Table.valid537⟩
private theorem row538 : TableAt 538 :=
  ⟨EFL64Table.anchors538, EFL64Table.rows538, by decide +kernel, EFL64Table.valid538⟩
private theorem row539 : TableAt 539 :=
  ⟨EFL64Table.anchors539, EFL64Table.rows539, by decide +kernel, EFL64Table.valid539⟩

theorem covered : CoversRange TableAt 528 540 := by
  refine fromOffset (Goal := TableAt) (lo := 528) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row528
  · exact row529
  · exact row530
  · exact row531
  · exact row532
  · exact row533
  · exact row534
  · exact row535
  · exact row536
  · exact row537
  · exact row538
  · exact row539

end EFL64Assembly.TableLink0528
