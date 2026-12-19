module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0684_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0684
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row684 : TableAt 684 :=
  ⟨EFL64Table.anchors684, EFL64Table.rows684, by decide +kernel, EFL64Table.valid684⟩
private theorem row685 : TableAt 685 :=
  ⟨EFL64Table.anchors685, EFL64Table.rows685, by decide +kernel, EFL64Table.valid685⟩
private theorem row686 : TableAt 686 :=
  ⟨EFL64Table.anchors686, EFL64Table.rows686, by decide +kernel, EFL64Table.valid686⟩
private theorem row687 : TableAt 687 :=
  ⟨EFL64Table.anchors687, EFL64Table.rows687, by decide +kernel, EFL64Table.valid687⟩
private theorem row688 : TableAt 688 :=
  ⟨EFL64Table.anchors688, EFL64Table.rows688, by decide +kernel, EFL64Table.valid688⟩
private theorem row689 : TableAt 689 :=
  ⟨EFL64Table.anchors689, EFL64Table.rows689, by decide +kernel, EFL64Table.valid689⟩
private theorem row690 : TableAt 690 :=
  ⟨EFL64Table.anchors690, EFL64Table.rows690, by decide +kernel, EFL64Table.valid690⟩
private theorem row691 : TableAt 691 :=
  ⟨EFL64Table.anchors691, EFL64Table.rows691, by decide +kernel, EFL64Table.valid691⟩
private theorem row692 : TableAt 692 :=
  ⟨EFL64Table.anchors692, EFL64Table.rows692, by decide +kernel, EFL64Table.valid692⟩
private theorem row693 : TableAt 693 :=
  ⟨EFL64Table.anchors693, EFL64Table.rows693, by decide +kernel, EFL64Table.valid693⟩
private theorem row694 : TableAt 694 :=
  ⟨EFL64Table.anchors694, EFL64Table.rows694, by decide +kernel, EFL64Table.valid694⟩
private theorem row695 : TableAt 695 :=
  ⟨EFL64Table.anchors695, EFL64Table.rows695, by decide +kernel, EFL64Table.valid695⟩

theorem covered : CoversRange TableAt 684 696 := by
  refine fromOffset (Goal := TableAt) (lo := 684) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row684
  · exact row685
  · exact row686
  · exact row687
  · exact row688
  · exact row689
  · exact row690
  · exact row691
  · exact row692
  · exact row693
  · exact row694
  · exact row695

end EFL64Assembly.TableLink0684
