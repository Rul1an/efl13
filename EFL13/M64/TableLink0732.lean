module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0732_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0732
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row732 : TableAt 732 :=
  ⟨EFL64Table.anchors732, EFL64Table.rows732, by decide +kernel, EFL64Table.valid732⟩
private theorem row733 : TableAt 733 :=
  ⟨EFL64Table.anchors733, EFL64Table.rows733, by decide +kernel, EFL64Table.valid733⟩
private theorem row734 : TableAt 734 :=
  ⟨EFL64Table.anchors734, EFL64Table.rows734, by decide +kernel, EFL64Table.valid734⟩
private theorem row735 : TableAt 735 :=
  ⟨EFL64Table.anchors735, EFL64Table.rows735, by decide +kernel, EFL64Table.valid735⟩
private theorem row736 : TableAt 736 :=
  ⟨EFL64Table.anchors736, EFL64Table.rows736, by decide +kernel, EFL64Table.valid736⟩
private theorem row737 : TableAt 737 :=
  ⟨EFL64Table.anchors737, EFL64Table.rows737, by decide +kernel, EFL64Table.valid737⟩
private theorem row738 : TableAt 738 :=
  ⟨EFL64Table.anchors738, EFL64Table.rows738, by decide +kernel, EFL64Table.valid738⟩
private theorem row739 : TableAt 739 :=
  ⟨EFL64Table.anchors739, EFL64Table.rows739, by decide +kernel, EFL64Table.valid739⟩
private theorem row740 : TableAt 740 :=
  ⟨EFL64Table.anchors740, EFL64Table.rows740, by decide +kernel, EFL64Table.valid740⟩
private theorem row741 : TableAt 741 :=
  ⟨EFL64Table.anchors741, EFL64Table.rows741, by decide +kernel, EFL64Table.valid741⟩
private theorem row742 : TableAt 742 :=
  ⟨EFL64Table.anchors742, EFL64Table.rows742, by decide +kernel, EFL64Table.valid742⟩
private theorem row743 : TableAt 743 :=
  ⟨EFL64Table.anchors743, EFL64Table.rows743, by decide +kernel, EFL64Table.valid743⟩

theorem covered : CoversRange TableAt 732 744 := by
  refine fromOffset (Goal := TableAt) (lo := 732) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row732
  · exact row733
  · exact row734
  · exact row735
  · exact row736
  · exact row737
  · exact row738
  · exact row739
  · exact row740
  · exact row741
  · exact row742
  · exact row743

end EFL64Assembly.TableLink0732
