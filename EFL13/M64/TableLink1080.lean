module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1080_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1080
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1080 : TableAt 1080 :=
  ⟨EFL64Table.anchors1080, EFL64Table.rows1080, by decide +kernel, EFL64Table.valid1080⟩
private theorem row1081 : TableAt 1081 :=
  ⟨EFL64Table.anchors1081, EFL64Table.rows1081, by decide +kernel, EFL64Table.valid1081⟩
private theorem row1082 : TableAt 1082 :=
  ⟨EFL64Table.anchors1082, EFL64Table.rows1082, by decide +kernel, EFL64Table.valid1082⟩
private theorem row1083 : TableAt 1083 :=
  ⟨EFL64Table.anchors1083, EFL64Table.rows1083, by decide +kernel, EFL64Table.valid1083⟩
private theorem row1084 : TableAt 1084 :=
  ⟨EFL64Table.anchors1084, EFL64Table.rows1084, by decide +kernel, EFL64Table.valid1084⟩
private theorem row1085 : TableAt 1085 :=
  ⟨EFL64Table.anchors1085, EFL64Table.rows1085, by decide +kernel, EFL64Table.valid1085⟩
private theorem row1086 : TableAt 1086 :=
  ⟨EFL64Table.anchors1086, EFL64Table.rows1086, by decide +kernel, EFL64Table.valid1086⟩
private theorem row1087 : TableAt 1087 :=
  ⟨EFL64Table.anchors1087, EFL64Table.rows1087, by decide +kernel, EFL64Table.valid1087⟩
private theorem row1088 : TableAt 1088 :=
  ⟨EFL64Table.anchors1088, EFL64Table.rows1088, by decide +kernel, EFL64Table.valid1088⟩
private theorem row1089 : TableAt 1089 :=
  ⟨EFL64Table.anchors1089, EFL64Table.rows1089, by decide +kernel, EFL64Table.valid1089⟩
private theorem row1090 : TableAt 1090 :=
  ⟨EFL64Table.anchors1090, EFL64Table.rows1090, by decide +kernel, EFL64Table.valid1090⟩
private theorem row1091 : TableAt 1091 :=
  ⟨EFL64Table.anchors1091, EFL64Table.rows1091, by decide +kernel, EFL64Table.valid1091⟩

theorem covered : CoversRange TableAt 1080 1092 := by
  refine fromOffset (Goal := TableAt) (lo := 1080) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1080
  · exact row1081
  · exact row1082
  · exact row1083
  · exact row1084
  · exact row1085
  · exact row1086
  · exact row1087
  · exact row1088
  · exact row1089
  · exact row1090
  · exact row1091

end EFL64Assembly.TableLink1080
