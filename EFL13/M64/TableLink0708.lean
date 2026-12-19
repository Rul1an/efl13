module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0708_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0708
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row708 : TableAt 708 :=
  ⟨EFL64Table.anchors708, EFL64Table.rows708, by decide +kernel, EFL64Table.valid708⟩
private theorem row709 : TableAt 709 :=
  ⟨EFL64Table.anchors709, EFL64Table.rows709, by decide +kernel, EFL64Table.valid709⟩
private theorem row710 : TableAt 710 :=
  ⟨EFL64Table.anchors710, EFL64Table.rows710, by decide +kernel, EFL64Table.valid710⟩
private theorem row711 : TableAt 711 :=
  ⟨EFL64Table.anchors711, EFL64Table.rows711, by decide +kernel, EFL64Table.valid711⟩
private theorem row712 : TableAt 712 :=
  ⟨EFL64Table.anchors712, EFL64Table.rows712, by decide +kernel, EFL64Table.valid712⟩
private theorem row713 : TableAt 713 :=
  ⟨EFL64Table.anchors713, EFL64Table.rows713, by decide +kernel, EFL64Table.valid713⟩
private theorem row714 : TableAt 714 :=
  ⟨EFL64Table.anchors714, EFL64Table.rows714, by decide +kernel, EFL64Table.valid714⟩
private theorem row715 : TableAt 715 :=
  ⟨EFL64Table.anchors715, EFL64Table.rows715, by decide +kernel, EFL64Table.valid715⟩
private theorem row716 : TableAt 716 :=
  ⟨EFL64Table.anchors716, EFL64Table.rows716, by decide +kernel, EFL64Table.valid716⟩
private theorem row717 : TableAt 717 :=
  ⟨EFL64Table.anchors717, EFL64Table.rows717, by decide +kernel, EFL64Table.valid717⟩
private theorem row718 : TableAt 718 :=
  ⟨EFL64Table.anchors718, EFL64Table.rows718, by decide +kernel, EFL64Table.valid718⟩
private theorem row719 : TableAt 719 :=
  ⟨EFL64Table.anchors719, EFL64Table.rows719, by decide +kernel, EFL64Table.valid719⟩

theorem covered : CoversRange TableAt 708 720 := by
  refine fromOffset (Goal := TableAt) (lo := 708) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row708
  · exact row709
  · exact row710
  · exact row711
  · exact row712
  · exact row713
  · exact row714
  · exact row715
  · exact row716
  · exact row717
  · exact row718
  · exact row719

end EFL64Assembly.TableLink0708
