module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0660_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0660
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row660 : TableAt 660 :=
  ⟨EFL64Table.anchors660, EFL64Table.rows660, by decide +kernel, EFL64Table.valid660⟩
private theorem row661 : TableAt 661 :=
  ⟨EFL64Table.anchors661, EFL64Table.rows661, by decide +kernel, EFL64Table.valid661⟩
private theorem row662 : TableAt 662 :=
  ⟨EFL64Table.anchors662, EFL64Table.rows662, by decide +kernel, EFL64Table.valid662⟩
private theorem row663 : TableAt 663 :=
  ⟨EFL64Table.anchors663, EFL64Table.rows663, by decide +kernel, EFL64Table.valid663⟩
private theorem row664 : TableAt 664 :=
  ⟨EFL64Table.anchors664, EFL64Table.rows664, by decide +kernel, EFL64Table.valid664⟩
private theorem row665 : TableAt 665 :=
  ⟨EFL64Table.anchors665, EFL64Table.rows665, by decide +kernel, EFL64Table.valid665⟩
private theorem row666 : TableAt 666 :=
  ⟨EFL64Table.anchors666, EFL64Table.rows666, by decide +kernel, EFL64Table.valid666⟩
private theorem row667 : TableAt 667 :=
  ⟨EFL64Table.anchors667, EFL64Table.rows667, by decide +kernel, EFL64Table.valid667⟩
private theorem row668 : TableAt 668 :=
  ⟨EFL64Table.anchors668, EFL64Table.rows668, by decide +kernel, EFL64Table.valid668⟩
private theorem row669 : TableAt 669 :=
  ⟨EFL64Table.anchors669, EFL64Table.rows669, by decide +kernel, EFL64Table.valid669⟩
private theorem row670 : TableAt 670 :=
  ⟨EFL64Table.anchors670, EFL64Table.rows670, by decide +kernel, EFL64Table.valid670⟩
private theorem row671 : TableAt 671 :=
  ⟨EFL64Table.anchors671, EFL64Table.rows671, by decide +kernel, EFL64Table.valid671⟩

theorem covered : CoversRange TableAt 660 672 := by
  refine fromOffset (Goal := TableAt) (lo := 660) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row660
  · exact row661
  · exact row662
  · exact row663
  · exact row664
  · exact row665
  · exact row666
  · exact row667
  · exact row668
  · exact row669
  · exact row670
  · exact row671

end EFL64Assembly.TableLink0660
