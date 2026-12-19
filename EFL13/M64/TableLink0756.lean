module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0756_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0756
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row756 : TableAt 756 :=
  ⟨EFL64Table.anchors756, EFL64Table.rows756, by decide +kernel, EFL64Table.valid756⟩
private theorem row757 : TableAt 757 :=
  ⟨EFL64Table.anchors757, EFL64Table.rows757, by decide +kernel, EFL64Table.valid757⟩
private theorem row758 : TableAt 758 :=
  ⟨EFL64Table.anchors758, EFL64Table.rows758, by decide +kernel, EFL64Table.valid758⟩
private theorem row759 : TableAt 759 :=
  ⟨EFL64Table.anchors759, EFL64Table.rows759, by decide +kernel, EFL64Table.valid759⟩
private theorem row760 : TableAt 760 :=
  ⟨EFL64Table.anchors760, EFL64Table.rows760, by decide +kernel, EFL64Table.valid760⟩
private theorem row761 : TableAt 761 :=
  ⟨EFL64Table.anchors761, EFL64Table.rows761, by decide +kernel, EFL64Table.valid761⟩
private theorem row762 : TableAt 762 :=
  ⟨EFL64Table.anchors762, EFL64Table.rows762, by decide +kernel, EFL64Table.valid762⟩
private theorem row763 : TableAt 763 :=
  ⟨EFL64Table.anchors763, EFL64Table.rows763, by decide +kernel, EFL64Table.valid763⟩
private theorem row764 : TableAt 764 :=
  ⟨EFL64Table.anchors764, EFL64Table.rows764, by decide +kernel, EFL64Table.valid764⟩
private theorem row765 : TableAt 765 :=
  ⟨EFL64Table.anchors765, EFL64Table.rows765, by decide +kernel, EFL64Table.valid765⟩
private theorem row766 : TableAt 766 :=
  ⟨EFL64Table.anchors766, EFL64Table.rows766, by decide +kernel, EFL64Table.valid766⟩
private theorem row767 : TableAt 767 :=
  ⟨EFL64Table.anchors767, EFL64Table.rows767, by decide +kernel, EFL64Table.valid767⟩

theorem covered : CoversRange TableAt 756 768 := by
  refine fromOffset (Goal := TableAt) (lo := 756) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row756
  · exact row757
  · exact row758
  · exact row759
  · exact row760
  · exact row761
  · exact row762
  · exact row763
  · exact row764
  · exact row765
  · exact row766
  · exact row767

end EFL64Assembly.TableLink0756
