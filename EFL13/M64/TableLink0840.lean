module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0840_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0840
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row840 : TableAt 840 :=
  ⟨EFL64Table.anchors840, EFL64Table.rows840, by decide +kernel, EFL64Table.valid840⟩
private theorem row841 : TableAt 841 :=
  ⟨EFL64Table.anchors841, EFL64Table.rows841, by decide +kernel, EFL64Table.valid841⟩
private theorem row842 : TableAt 842 :=
  ⟨EFL64Table.anchors842, EFL64Table.rows842, by decide +kernel, EFL64Table.valid842⟩
private theorem row843 : TableAt 843 :=
  ⟨EFL64Table.anchors843, EFL64Table.rows843, by decide +kernel, EFL64Table.valid843⟩
private theorem row844 : TableAt 844 :=
  ⟨EFL64Table.anchors844, EFL64Table.rows844, by decide +kernel, EFL64Table.valid844⟩
private theorem row845 : TableAt 845 :=
  ⟨EFL64Table.anchors845, EFL64Table.rows845, by decide +kernel, EFL64Table.valid845⟩
private theorem row846 : TableAt 846 :=
  ⟨EFL64Table.anchors846, EFL64Table.rows846, by decide +kernel, EFL64Table.valid846⟩
private theorem row847 : TableAt 847 :=
  ⟨EFL64Table.anchors847, EFL64Table.rows847, by decide +kernel, EFL64Table.valid847⟩
private theorem row848 : TableAt 848 :=
  ⟨EFL64Table.anchors848, EFL64Table.rows848, by decide +kernel, EFL64Table.valid848⟩
private theorem row849 : TableAt 849 :=
  ⟨EFL64Table.anchors849, EFL64Table.rows849, by decide +kernel, EFL64Table.valid849⟩
private theorem row850 : TableAt 850 :=
  ⟨EFL64Table.anchors850, EFL64Table.rows850, by decide +kernel, EFL64Table.valid850⟩
private theorem row851 : TableAt 851 :=
  ⟨EFL64Table.anchors851, EFL64Table.rows851, by decide +kernel, EFL64Table.valid851⟩

theorem covered : CoversRange TableAt 840 852 := by
  refine fromOffset (Goal := TableAt) (lo := 840) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row840
  · exact row841
  · exact row842
  · exact row843
  · exact row844
  · exact row845
  · exact row846
  · exact row847
  · exact row848
  · exact row849
  · exact row850
  · exact row851

end EFL64Assembly.TableLink0840
