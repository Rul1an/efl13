module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0672_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0672
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row672 : TableAt 672 :=
  ⟨EFL64Table.anchors672, EFL64Table.rows672, by decide +kernel, EFL64Table.valid672⟩
private theorem row673 : TableAt 673 :=
  ⟨EFL64Table.anchors673, EFL64Table.rows673, by decide +kernel, EFL64Table.valid673⟩
private theorem row674 : TableAt 674 :=
  ⟨EFL64Table.anchors674, EFL64Table.rows674, by decide +kernel, EFL64Table.valid674⟩
private theorem row675 : TableAt 675 :=
  ⟨EFL64Table.anchors675, EFL64Table.rows675, by decide +kernel, EFL64Table.valid675⟩
private theorem row676 : TableAt 676 :=
  ⟨EFL64Table.anchors676, EFL64Table.rows676, by decide +kernel, EFL64Table.valid676⟩
private theorem row677 : TableAt 677 :=
  ⟨EFL64Table.anchors677, EFL64Table.rows677, by decide +kernel, EFL64Table.valid677⟩
private theorem row678 : TableAt 678 :=
  ⟨EFL64Table.anchors678, EFL64Table.rows678, by decide +kernel, EFL64Table.valid678⟩
private theorem row679 : TableAt 679 :=
  ⟨EFL64Table.anchors679, EFL64Table.rows679, by decide +kernel, EFL64Table.valid679⟩
private theorem row680 : TableAt 680 :=
  ⟨EFL64Table.anchors680, EFL64Table.rows680, by decide +kernel, EFL64Table.valid680⟩
private theorem row681 : TableAt 681 :=
  ⟨EFL64Table.anchors681, EFL64Table.rows681, by decide +kernel, EFL64Table.valid681⟩
private theorem row682 : TableAt 682 :=
  ⟨EFL64Table.anchors682, EFL64Table.rows682, by decide +kernel, EFL64Table.valid682⟩
private theorem row683 : TableAt 683 :=
  ⟨EFL64Table.anchors683, EFL64Table.rows683, by decide +kernel, EFL64Table.valid683⟩

theorem covered : CoversRange TableAt 672 684 := by
  refine fromOffset (Goal := TableAt) (lo := 672) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row672
  · exact row673
  · exact row674
  · exact row675
  · exact row676
  · exact row677
  · exact row678
  · exact row679
  · exact row680
  · exact row681
  · exact row682
  · exact row683

end EFL64Assembly.TableLink0672
