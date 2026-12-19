module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0720_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0720
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row720 : TableAt 720 :=
  ⟨EFL64Table.anchors720, EFL64Table.rows720, by decide +kernel, EFL64Table.valid720⟩
private theorem row721 : TableAt 721 :=
  ⟨EFL64Table.anchors721, EFL64Table.rows721, by decide +kernel, EFL64Table.valid721⟩
private theorem row722 : TableAt 722 :=
  ⟨EFL64Table.anchors722, EFL64Table.rows722, by decide +kernel, EFL64Table.valid722⟩
private theorem row723 : TableAt 723 :=
  ⟨EFL64Table.anchors723, EFL64Table.rows723, by decide +kernel, EFL64Table.valid723⟩
private theorem row724 : TableAt 724 :=
  ⟨EFL64Table.anchors724, EFL64Table.rows724, by decide +kernel, EFL64Table.valid724⟩
private theorem row725 : TableAt 725 :=
  ⟨EFL64Table.anchors725, EFL64Table.rows725, by decide +kernel, EFL64Table.valid725⟩
private theorem row726 : TableAt 726 :=
  ⟨EFL64Table.anchors726, EFL64Table.rows726, by decide +kernel, EFL64Table.valid726⟩
private theorem row727 : TableAt 727 :=
  ⟨EFL64Table.anchors727, EFL64Table.rows727, by decide +kernel, EFL64Table.valid727⟩
private theorem row728 : TableAt 728 :=
  ⟨EFL64Table.anchors728, EFL64Table.rows728, by decide +kernel, EFL64Table.valid728⟩
private theorem row729 : TableAt 729 :=
  ⟨EFL64Table.anchors729, EFL64Table.rows729, by decide +kernel, EFL64Table.valid729⟩
private theorem row730 : TableAt 730 :=
  ⟨EFL64Table.anchors730, EFL64Table.rows730, by decide +kernel, EFL64Table.valid730⟩
private theorem row731 : TableAt 731 :=
  ⟨EFL64Table.anchors731, EFL64Table.rows731, by decide +kernel, EFL64Table.valid731⟩

theorem covered : CoversRange TableAt 720 732 := by
  refine fromOffset (Goal := TableAt) (lo := 720) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row720
  · exact row721
  · exact row722
  · exact row723
  · exact row724
  · exact row725
  · exact row726
  · exact row727
  · exact row728
  · exact row729
  · exact row730
  · exact row731

end EFL64Assembly.TableLink0720
