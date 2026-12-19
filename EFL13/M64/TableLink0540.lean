module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0540_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0540
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row540 : TableAt 540 :=
  ⟨EFL64Table.anchors540, EFL64Table.rows540, by decide +kernel, EFL64Table.valid540⟩
private theorem row541 : TableAt 541 :=
  ⟨EFL64Table.anchors541, EFL64Table.rows541, by decide +kernel, EFL64Table.valid541⟩
private theorem row542 : TableAt 542 :=
  ⟨EFL64Table.anchors542, EFL64Table.rows542, by decide +kernel, EFL64Table.valid542⟩
private theorem row543 : TableAt 543 :=
  ⟨EFL64Table.anchors543, EFL64Table.rows543, by decide +kernel, EFL64Table.valid543⟩
private theorem row544 : TableAt 544 :=
  ⟨EFL64Table.anchors544, EFL64Table.rows544, by decide +kernel, EFL64Table.valid544⟩
private theorem row545 : TableAt 545 :=
  ⟨EFL64Table.anchors545, EFL64Table.rows545, by decide +kernel, EFL64Table.valid545⟩
private theorem row546 : TableAt 546 :=
  ⟨EFL64Table.anchors546, EFL64Table.rows546, by decide +kernel, EFL64Table.valid546⟩
private theorem row547 : TableAt 547 :=
  ⟨EFL64Table.anchors547, EFL64Table.rows547, by decide +kernel, EFL64Table.valid547⟩
private theorem row548 : TableAt 548 :=
  ⟨EFL64Table.anchors548, EFL64Table.rows548, by decide +kernel, EFL64Table.valid548⟩
private theorem row549 : TableAt 549 :=
  ⟨EFL64Table.anchors549, EFL64Table.rows549, by decide +kernel, EFL64Table.valid549⟩
private theorem row550 : TableAt 550 :=
  ⟨EFL64Table.anchors550, EFL64Table.rows550, by decide +kernel, EFL64Table.valid550⟩
private theorem row551 : TableAt 551 :=
  ⟨EFL64Table.anchors551, EFL64Table.rows551, by decide +kernel, EFL64Table.valid551⟩

theorem covered : CoversRange TableAt 540 552 := by
  refine fromOffset (Goal := TableAt) (lo := 540) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row540
  · exact row541
  · exact row542
  · exact row543
  · exact row544
  · exact row545
  · exact row546
  · exact row547
  · exact row548
  · exact row549
  · exact row550
  · exact row551

end EFL64Assembly.TableLink0540
