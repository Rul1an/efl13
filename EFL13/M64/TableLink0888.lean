module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0888_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0888
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row888 : TableAt 888 :=
  ⟨EFL64Table.anchors888, EFL64Table.rows888, by decide +kernel, EFL64Table.valid888⟩
private theorem row889 : TableAt 889 :=
  ⟨EFL64Table.anchors889, EFL64Table.rows889, by decide +kernel, EFL64Table.valid889⟩
private theorem row890 : TableAt 890 :=
  ⟨EFL64Table.anchors890, EFL64Table.rows890, by decide +kernel, EFL64Table.valid890⟩
private theorem row891 : TableAt 891 :=
  ⟨EFL64Table.anchors891, EFL64Table.rows891, by decide +kernel, EFL64Table.valid891⟩
private theorem row892 : TableAt 892 :=
  ⟨EFL64Table.anchors892, EFL64Table.rows892, by decide +kernel, EFL64Table.valid892⟩
private theorem row893 : TableAt 893 :=
  ⟨EFL64Table.anchors893, EFL64Table.rows893, by decide +kernel, EFL64Table.valid893⟩
private theorem row894 : TableAt 894 :=
  ⟨EFL64Table.anchors894, EFL64Table.rows894, by decide +kernel, EFL64Table.valid894⟩
private theorem row895 : TableAt 895 :=
  ⟨EFL64Table.anchors895, EFL64Table.rows895, by decide +kernel, EFL64Table.valid895⟩
private theorem row896 : TableAt 896 :=
  ⟨EFL64Table.anchors896, EFL64Table.rows896, by decide +kernel, EFL64Table.valid896⟩
private theorem row897 : TableAt 897 :=
  ⟨EFL64Table.anchors897, EFL64Table.rows897, by decide +kernel, EFL64Table.valid897⟩
private theorem row898 : TableAt 898 :=
  ⟨EFL64Table.anchors898, EFL64Table.rows898, by decide +kernel, EFL64Table.valid898⟩
private theorem row899 : TableAt 899 :=
  ⟨EFL64Table.anchors899, EFL64Table.rows899, by decide +kernel, EFL64Table.valid899⟩

theorem covered : CoversRange TableAt 888 900 := by
  refine fromOffset (Goal := TableAt) (lo := 888) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row888
  · exact row889
  · exact row890
  · exact row891
  · exact row892
  · exact row893
  · exact row894
  · exact row895
  · exact row896
  · exact row897
  · exact row898
  · exact row899

end EFL64Assembly.TableLink0888
