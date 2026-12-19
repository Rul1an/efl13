module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0636_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0636
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row636 : TableAt 636 :=
  ⟨EFL64Table.anchors636, EFL64Table.rows636, by decide +kernel, EFL64Table.valid636⟩
private theorem row637 : TableAt 637 :=
  ⟨EFL64Table.anchors637, EFL64Table.rows637, by decide +kernel, EFL64Table.valid637⟩
private theorem row638 : TableAt 638 :=
  ⟨EFL64Table.anchors638, EFL64Table.rows638, by decide +kernel, EFL64Table.valid638⟩
private theorem row639 : TableAt 639 :=
  ⟨EFL64Table.anchors639, EFL64Table.rows639, by decide +kernel, EFL64Table.valid639⟩
private theorem row640 : TableAt 640 :=
  ⟨EFL64Table.anchors640, EFL64Table.rows640, by decide +kernel, EFL64Table.valid640⟩
private theorem row641 : TableAt 641 :=
  ⟨EFL64Table.anchors641, EFL64Table.rows641, by decide +kernel, EFL64Table.valid641⟩
private theorem row642 : TableAt 642 :=
  ⟨EFL64Table.anchors642, EFL64Table.rows642, by decide +kernel, EFL64Table.valid642⟩
private theorem row643 : TableAt 643 :=
  ⟨EFL64Table.anchors643, EFL64Table.rows643, by decide +kernel, EFL64Table.valid643⟩
private theorem row644 : TableAt 644 :=
  ⟨EFL64Table.anchors644, EFL64Table.rows644, by decide +kernel, EFL64Table.valid644⟩
private theorem row645 : TableAt 645 :=
  ⟨EFL64Table.anchors645, EFL64Table.rows645, by decide +kernel, EFL64Table.valid645⟩
private theorem row646 : TableAt 646 :=
  ⟨EFL64Table.anchors646, EFL64Table.rows646, by decide +kernel, EFL64Table.valid646⟩
private theorem row647 : TableAt 647 :=
  ⟨EFL64Table.anchors647, EFL64Table.rows647, by decide +kernel, EFL64Table.valid647⟩

theorem covered : CoversRange TableAt 636 648 := by
  refine fromOffset (Goal := TableAt) (lo := 636) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row636
  · exact row637
  · exact row638
  · exact row639
  · exact row640
  · exact row641
  · exact row642
  · exact row643
  · exact row644
  · exact row645
  · exact row646
  · exact row647

end EFL64Assembly.TableLink0636
