module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0744_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0744
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row744 : TableAt 744 :=
  ⟨EFL64Table.anchors744, EFL64Table.rows744, by decide +kernel, EFL64Table.valid744⟩
private theorem row745 : TableAt 745 :=
  ⟨EFL64Table.anchors745, EFL64Table.rows745, by decide +kernel, EFL64Table.valid745⟩
private theorem row746 : TableAt 746 :=
  ⟨EFL64Table.anchors746, EFL64Table.rows746, by decide +kernel, EFL64Table.valid746⟩
private theorem row747 : TableAt 747 :=
  ⟨EFL64Table.anchors747, EFL64Table.rows747, by decide +kernel, EFL64Table.valid747⟩
private theorem row748 : TableAt 748 :=
  ⟨EFL64Table.anchors748, EFL64Table.rows748, by decide +kernel, EFL64Table.valid748⟩
private theorem row749 : TableAt 749 :=
  ⟨EFL64Table.anchors749, EFL64Table.rows749, by decide +kernel, EFL64Table.valid749⟩
private theorem row750 : TableAt 750 :=
  ⟨EFL64Table.anchors750, EFL64Table.rows750, by decide +kernel, EFL64Table.valid750⟩
private theorem row751 : TableAt 751 :=
  ⟨EFL64Table.anchors751, EFL64Table.rows751, by decide +kernel, EFL64Table.valid751⟩
private theorem row752 : TableAt 752 :=
  ⟨EFL64Table.anchors752, EFL64Table.rows752, by decide +kernel, EFL64Table.valid752⟩
private theorem row753 : TableAt 753 :=
  ⟨EFL64Table.anchors753, EFL64Table.rows753, by decide +kernel, EFL64Table.valid753⟩
private theorem row754 : TableAt 754 :=
  ⟨EFL64Table.anchors754, EFL64Table.rows754, by decide +kernel, EFL64Table.valid754⟩
private theorem row755 : TableAt 755 :=
  ⟨EFL64Table.anchors755, EFL64Table.rows755, by decide +kernel, EFL64Table.valid755⟩

theorem covered : CoversRange TableAt 744 756 := by
  refine fromOffset (Goal := TableAt) (lo := 744) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row744
  · exact row745
  · exact row746
  · exact row747
  · exact row748
  · exact row749
  · exact row750
  · exact row751
  · exact row752
  · exact row753
  · exact row754
  · exact row755

end EFL64Assembly.TableLink0744
