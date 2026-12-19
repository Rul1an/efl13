module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0564_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0564
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row564 : TableAt 564 :=
  ⟨EFL64Table.anchors564, EFL64Table.rows564, by decide +kernel, EFL64Table.valid564⟩
private theorem row565 : TableAt 565 :=
  ⟨EFL64Table.anchors565, EFL64Table.rows565, by decide +kernel, EFL64Table.valid565⟩
private theorem row566 : TableAt 566 :=
  ⟨EFL64Table.anchors566, EFL64Table.rows566, by decide +kernel, EFL64Table.valid566⟩
private theorem row567 : TableAt 567 :=
  ⟨EFL64Table.anchors567, EFL64Table.rows567, by decide +kernel, EFL64Table.valid567⟩
private theorem row568 : TableAt 568 :=
  ⟨EFL64Table.anchors568, EFL64Table.rows568, by decide +kernel, EFL64Table.valid568⟩
private theorem row569 : TableAt 569 :=
  ⟨EFL64Table.anchors569, EFL64Table.rows569, by decide +kernel, EFL64Table.valid569⟩
private theorem row570 : TableAt 570 :=
  ⟨EFL64Table.anchors570, EFL64Table.rows570, by decide +kernel, EFL64Table.valid570⟩
private theorem row571 : TableAt 571 :=
  ⟨EFL64Table.anchors571, EFL64Table.rows571, by decide +kernel, EFL64Table.valid571⟩
private theorem row572 : TableAt 572 :=
  ⟨EFL64Table.anchors572, EFL64Table.rows572, by decide +kernel, EFL64Table.valid572⟩
private theorem row573 : TableAt 573 :=
  ⟨EFL64Table.anchors573, EFL64Table.rows573, by decide +kernel, EFL64Table.valid573⟩
private theorem row574 : TableAt 574 :=
  ⟨EFL64Table.anchors574, EFL64Table.rows574, by decide +kernel, EFL64Table.valid574⟩
private theorem row575 : TableAt 575 :=
  ⟨EFL64Table.anchors575, EFL64Table.rows575, by decide +kernel, EFL64Table.valid575⟩

theorem covered : CoversRange TableAt 564 576 := by
  refine fromOffset (Goal := TableAt) (lo := 564) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row564
  · exact row565
  · exact row566
  · exact row567
  · exact row568
  · exact row569
  · exact row570
  · exact row571
  · exact row572
  · exact row573
  · exact row574
  · exact row575

end EFL64Assembly.TableLink0564
