module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0792_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0792
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row792 : TableAt 792 :=
  ⟨EFL64Table.anchors792, EFL64Table.rows792, by decide +kernel, EFL64Table.valid792⟩
private theorem row793 : TableAt 793 :=
  ⟨EFL64Table.anchors793, EFL64Table.rows793, by decide +kernel, EFL64Table.valid793⟩
private theorem row794 : TableAt 794 :=
  ⟨EFL64Table.anchors794, EFL64Table.rows794, by decide +kernel, EFL64Table.valid794⟩
private theorem row795 : TableAt 795 :=
  ⟨EFL64Table.anchors795, EFL64Table.rows795, by decide +kernel, EFL64Table.valid795⟩
private theorem row796 : TableAt 796 :=
  ⟨EFL64Table.anchors796, EFL64Table.rows796, by decide +kernel, EFL64Table.valid796⟩
private theorem row797 : TableAt 797 :=
  ⟨EFL64Table.anchors797, EFL64Table.rows797, by decide +kernel, EFL64Table.valid797⟩
private theorem row798 : TableAt 798 :=
  ⟨EFL64Table.anchors798, EFL64Table.rows798, by decide +kernel, EFL64Table.valid798⟩
private theorem row799 : TableAt 799 :=
  ⟨EFL64Table.anchors799, EFL64Table.rows799, by decide +kernel, EFL64Table.valid799⟩
private theorem row800 : TableAt 800 :=
  ⟨EFL64Table.anchors800, EFL64Table.rows800, by decide +kernel, EFL64Table.valid800⟩
private theorem row801 : TableAt 801 :=
  ⟨EFL64Table.anchors801, EFL64Table.rows801, by decide +kernel, EFL64Table.valid801⟩
private theorem row802 : TableAt 802 :=
  ⟨EFL64Table.anchors802, EFL64Table.rows802, by decide +kernel, EFL64Table.valid802⟩
private theorem row803 : TableAt 803 :=
  ⟨EFL64Table.anchors803, EFL64Table.rows803, by decide +kernel, EFL64Table.valid803⟩

theorem covered : CoversRange TableAt 792 804 := by
  refine fromOffset (Goal := TableAt) (lo := 792) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row792
  · exact row793
  · exact row794
  · exact row795
  · exact row796
  · exact row797
  · exact row798
  · exact row799
  · exact row800
  · exact row801
  · exact row802
  · exact row803

end EFL64Assembly.TableLink0792
