module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0948_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0948
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row948 : TableAt 948 :=
  ⟨EFL64Table.anchors948, EFL64Table.rows948, by decide +kernel, EFL64Table.valid948⟩
private theorem row949 : TableAt 949 :=
  ⟨EFL64Table.anchors949, EFL64Table.rows949, by decide +kernel, EFL64Table.valid949⟩
private theorem row950 : TableAt 950 :=
  ⟨EFL64Table.anchors950, EFL64Table.rows950, by decide +kernel, EFL64Table.valid950⟩
private theorem row951 : TableAt 951 :=
  ⟨EFL64Table.anchors951, EFL64Table.rows951, by decide +kernel, EFL64Table.valid951⟩
private theorem row952 : TableAt 952 :=
  ⟨EFL64Table.anchors952, EFL64Table.rows952, by decide +kernel, EFL64Table.valid952⟩
private theorem row953 : TableAt 953 :=
  ⟨EFL64Table.anchors953, EFL64Table.rows953, by decide +kernel, EFL64Table.valid953⟩
private theorem row954 : TableAt 954 :=
  ⟨EFL64Table.anchors954, EFL64Table.rows954, by decide +kernel, EFL64Table.valid954⟩
private theorem row955 : TableAt 955 :=
  ⟨EFL64Table.anchors955, EFL64Table.rows955, by decide +kernel, EFL64Table.valid955⟩
private theorem row956 : TableAt 956 :=
  ⟨EFL64Table.anchors956, EFL64Table.rows956, by decide +kernel, EFL64Table.valid956⟩
private theorem row957 : TableAt 957 :=
  ⟨EFL64Table.anchors957, EFL64Table.rows957, by decide +kernel, EFL64Table.valid957⟩
private theorem row958 : TableAt 958 :=
  ⟨EFL64Table.anchors958, EFL64Table.rows958, by decide +kernel, EFL64Table.valid958⟩
private theorem row959 : TableAt 959 :=
  ⟨EFL64Table.anchors959, EFL64Table.rows959, by decide +kernel, EFL64Table.valid959⟩

theorem covered : CoversRange TableAt 948 960 := by
  refine fromOffset (Goal := TableAt) (lo := 948) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row948
  · exact row949
  · exact row950
  · exact row951
  · exact row952
  · exact row953
  · exact row954
  · exact row955
  · exact row956
  · exact row957
  · exact row958
  · exact row959

end EFL64Assembly.TableLink0948
