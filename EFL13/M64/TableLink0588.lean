module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0588_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0588
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row588 : TableAt 588 :=
  ⟨EFL64Table.anchors588, EFL64Table.rows588, by decide +kernel, EFL64Table.valid588⟩
private theorem row589 : TableAt 589 :=
  ⟨EFL64Table.anchors589, EFL64Table.rows589, by decide +kernel, EFL64Table.valid589⟩
private theorem row590 : TableAt 590 :=
  ⟨EFL64Table.anchors590, EFL64Table.rows590, by decide +kernel, EFL64Table.valid590⟩
private theorem row591 : TableAt 591 :=
  ⟨EFL64Table.anchors591, EFL64Table.rows591, by decide +kernel, EFL64Table.valid591⟩
private theorem row592 : TableAt 592 :=
  ⟨EFL64Table.anchors592, EFL64Table.rows592, by decide +kernel, EFL64Table.valid592⟩
private theorem row593 : TableAt 593 :=
  ⟨EFL64Table.anchors593, EFL64Table.rows593, by decide +kernel, EFL64Table.valid593⟩
private theorem row594 : TableAt 594 :=
  ⟨EFL64Table.anchors594, EFL64Table.rows594, by decide +kernel, EFL64Table.valid594⟩
private theorem row595 : TableAt 595 :=
  ⟨EFL64Table.anchors595, EFL64Table.rows595, by decide +kernel, EFL64Table.valid595⟩
private theorem row596 : TableAt 596 :=
  ⟨EFL64Table.anchors596, EFL64Table.rows596, by decide +kernel, EFL64Table.valid596⟩
private theorem row597 : TableAt 597 :=
  ⟨EFL64Table.anchors597, EFL64Table.rows597, by decide +kernel, EFL64Table.valid597⟩
private theorem row598 : TableAt 598 :=
  ⟨EFL64Table.anchors598, EFL64Table.rows598, by decide +kernel, EFL64Table.valid598⟩
private theorem row599 : TableAt 599 :=
  ⟨EFL64Table.anchors599, EFL64Table.rows599, by decide +kernel, EFL64Table.valid599⟩

theorem covered : CoversRange TableAt 588 600 := by
  refine fromOffset (Goal := TableAt) (lo := 588) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row588
  · exact row589
  · exact row590
  · exact row591
  · exact row592
  · exact row593
  · exact row594
  · exact row595
  · exact row596
  · exact row597
  · exact row598
  · exact row599

end EFL64Assembly.TableLink0588
