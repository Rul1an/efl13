module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1068_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1068
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1068 : TableAt 1068 :=
  ⟨EFL64Table.anchors1068, EFL64Table.rows1068, by decide +kernel, EFL64Table.valid1068⟩
private theorem row1069 : TableAt 1069 :=
  ⟨EFL64Table.anchors1069, EFL64Table.rows1069, by decide +kernel, EFL64Table.valid1069⟩
private theorem row1070 : TableAt 1070 :=
  ⟨EFL64Table.anchors1070, EFL64Table.rows1070, by decide +kernel, EFL64Table.valid1070⟩
private theorem row1071 : TableAt 1071 :=
  ⟨EFL64Table.anchors1071, EFL64Table.rows1071, by decide +kernel, EFL64Table.valid1071⟩
private theorem row1072 : TableAt 1072 :=
  ⟨EFL64Table.anchors1072, EFL64Table.rows1072, by decide +kernel, EFL64Table.valid1072⟩
private theorem row1073 : TableAt 1073 :=
  ⟨EFL64Table.anchors1073, EFL64Table.rows1073, by decide +kernel, EFL64Table.valid1073⟩
private theorem row1074 : TableAt 1074 :=
  ⟨EFL64Table.anchors1074, EFL64Table.rows1074, by decide +kernel, EFL64Table.valid1074⟩
private theorem row1075 : TableAt 1075 :=
  ⟨EFL64Table.anchors1075, EFL64Table.rows1075, by decide +kernel, EFL64Table.valid1075⟩
private theorem row1076 : TableAt 1076 :=
  ⟨EFL64Table.anchors1076, EFL64Table.rows1076, by decide +kernel, EFL64Table.valid1076⟩
private theorem row1077 : TableAt 1077 :=
  ⟨EFL64Table.anchors1077, EFL64Table.rows1077, by decide +kernel, EFL64Table.valid1077⟩
private theorem row1078 : TableAt 1078 :=
  ⟨EFL64Table.anchors1078, EFL64Table.rows1078, by decide +kernel, EFL64Table.valid1078⟩
private theorem row1079 : TableAt 1079 :=
  ⟨EFL64Table.anchors1079, EFL64Table.rows1079, by decide +kernel, EFL64Table.valid1079⟩

theorem covered : CoversRange TableAt 1068 1080 := by
  refine fromOffset (Goal := TableAt) (lo := 1068) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1068
  · exact row1069
  · exact row1070
  · exact row1071
  · exact row1072
  · exact row1073
  · exact row1074
  · exact row1075
  · exact row1076
  · exact row1077
  · exact row1078
  · exact row1079

end EFL64Assembly.TableLink1068
