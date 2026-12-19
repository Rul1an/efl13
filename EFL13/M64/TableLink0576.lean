module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0576_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0576
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row576 : TableAt 576 :=
  ⟨EFL64Table.anchors576, EFL64Table.rows576, by decide +kernel, EFL64Table.valid576⟩
private theorem row577 : TableAt 577 :=
  ⟨EFL64Table.anchors577, EFL64Table.rows577, by decide +kernel, EFL64Table.valid577⟩
private theorem row578 : TableAt 578 :=
  ⟨EFL64Table.anchors578, EFL64Table.rows578, by decide +kernel, EFL64Table.valid578⟩
private theorem row579 : TableAt 579 :=
  ⟨EFL64Table.anchors579, EFL64Table.rows579, by decide +kernel, EFL64Table.valid579⟩
private theorem row580 : TableAt 580 :=
  ⟨EFL64Table.anchors580, EFL64Table.rows580, by decide +kernel, EFL64Table.valid580⟩
private theorem row581 : TableAt 581 :=
  ⟨EFL64Table.anchors581, EFL64Table.rows581, by decide +kernel, EFL64Table.valid581⟩
private theorem row582 : TableAt 582 :=
  ⟨EFL64Table.anchors582, EFL64Table.rows582, by decide +kernel, EFL64Table.valid582⟩
private theorem row583 : TableAt 583 :=
  ⟨EFL64Table.anchors583, EFL64Table.rows583, by decide +kernel, EFL64Table.valid583⟩
private theorem row584 : TableAt 584 :=
  ⟨EFL64Table.anchors584, EFL64Table.rows584, by decide +kernel, EFL64Table.valid584⟩
private theorem row585 : TableAt 585 :=
  ⟨EFL64Table.anchors585, EFL64Table.rows585, by decide +kernel, EFL64Table.valid585⟩
private theorem row586 : TableAt 586 :=
  ⟨EFL64Table.anchors586, EFL64Table.rows586, by decide +kernel, EFL64Table.valid586⟩
private theorem row587 : TableAt 587 :=
  ⟨EFL64Table.anchors587, EFL64Table.rows587, by decide +kernel, EFL64Table.valid587⟩

theorem covered : CoversRange TableAt 576 588 := by
  refine fromOffset (Goal := TableAt) (lo := 576) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row576
  · exact row577
  · exact row578
  · exact row579
  · exact row580
  · exact row581
  · exact row582
  · exact row583
  · exact row584
  · exact row585
  · exact row586
  · exact row587

end EFL64Assembly.TableLink0576
