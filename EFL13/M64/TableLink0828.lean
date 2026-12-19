module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0828_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0828
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row828 : TableAt 828 :=
  ⟨EFL64Table.anchors828, EFL64Table.rows828, by decide +kernel, EFL64Table.valid828⟩
private theorem row829 : TableAt 829 :=
  ⟨EFL64Table.anchors829, EFL64Table.rows829, by decide +kernel, EFL64Table.valid829⟩
private theorem row830 : TableAt 830 :=
  ⟨EFL64Table.anchors830, EFL64Table.rows830, by decide +kernel, EFL64Table.valid830⟩
private theorem row831 : TableAt 831 :=
  ⟨EFL64Table.anchors831, EFL64Table.rows831, by decide +kernel, EFL64Table.valid831⟩
private theorem row832 : TableAt 832 :=
  ⟨EFL64Table.anchors832, EFL64Table.rows832, by decide +kernel, EFL64Table.valid832⟩
private theorem row833 : TableAt 833 :=
  ⟨EFL64Table.anchors833, EFL64Table.rows833, by decide +kernel, EFL64Table.valid833⟩
private theorem row834 : TableAt 834 :=
  ⟨EFL64Table.anchors834, EFL64Table.rows834, by decide +kernel, EFL64Table.valid834⟩
private theorem row835 : TableAt 835 :=
  ⟨EFL64Table.anchors835, EFL64Table.rows835, by decide +kernel, EFL64Table.valid835⟩
private theorem row836 : TableAt 836 :=
  ⟨EFL64Table.anchors836, EFL64Table.rows836, by decide +kernel, EFL64Table.valid836⟩
private theorem row837 : TableAt 837 :=
  ⟨EFL64Table.anchors837, EFL64Table.rows837, by decide +kernel, EFL64Table.valid837⟩
private theorem row838 : TableAt 838 :=
  ⟨EFL64Table.anchors838, EFL64Table.rows838, by decide +kernel, EFL64Table.valid838⟩
private theorem row839 : TableAt 839 :=
  ⟨EFL64Table.anchors839, EFL64Table.rows839, by decide +kernel, EFL64Table.valid839⟩

theorem covered : CoversRange TableAt 828 840 := by
  refine fromOffset (Goal := TableAt) (lo := 828) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row828
  · exact row829
  · exact row830
  · exact row831
  · exact row832
  · exact row833
  · exact row834
  · exact row835
  · exact row836
  · exact row837
  · exact row838
  · exact row839

end EFL64Assembly.TableLink0828
