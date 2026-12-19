module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1116_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1116
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1116 : TableAt 1116 :=
  ⟨EFL64Table.anchors1116, EFL64Table.rows1116, by decide +kernel, EFL64Table.valid1116⟩
private theorem row1117 : TableAt 1117 :=
  ⟨EFL64Table.anchors1117, EFL64Table.rows1117, by decide +kernel, EFL64Table.valid1117⟩
private theorem row1118 : TableAt 1118 :=
  ⟨EFL64Table.anchors1118, EFL64Table.rows1118, by decide +kernel, EFL64Table.valid1118⟩
private theorem row1119 : TableAt 1119 :=
  ⟨EFL64Table.anchors1119, EFL64Table.rows1119, by decide +kernel, EFL64Table.valid1119⟩
private theorem row1120 : TableAt 1120 :=
  ⟨EFL64Table.anchors1120, EFL64Table.rows1120, by decide +kernel, EFL64Table.valid1120⟩
private theorem row1121 : TableAt 1121 :=
  ⟨EFL64Table.anchors1121, EFL64Table.rows1121, by decide +kernel, EFL64Table.valid1121⟩
private theorem row1122 : TableAt 1122 :=
  ⟨EFL64Table.anchors1122, EFL64Table.rows1122, by decide +kernel, EFL64Table.valid1122⟩
private theorem row1123 : TableAt 1123 :=
  ⟨EFL64Table.anchors1123, EFL64Table.rows1123, by decide +kernel, EFL64Table.valid1123⟩
private theorem row1124 : TableAt 1124 :=
  ⟨EFL64Table.anchors1124, EFL64Table.rows1124, by decide +kernel, EFL64Table.valid1124⟩
private theorem row1125 : TableAt 1125 :=
  ⟨EFL64Table.anchors1125, EFL64Table.rows1125, by decide +kernel, EFL64Table.valid1125⟩
private theorem row1126 : TableAt 1126 :=
  ⟨EFL64Table.anchors1126, EFL64Table.rows1126, by decide +kernel, EFL64Table.valid1126⟩
private theorem row1127 : TableAt 1127 :=
  ⟨EFL64Table.anchors1127, EFL64Table.rows1127, by decide +kernel, EFL64Table.valid1127⟩

theorem covered : CoversRange TableAt 1116 1128 := by
  refine fromOffset (Goal := TableAt) (lo := 1116) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1116
  · exact row1117
  · exact row1118
  · exact row1119
  · exact row1120
  · exact row1121
  · exact row1122
  · exact row1123
  · exact row1124
  · exact row1125
  · exact row1126
  · exact row1127

end EFL64Assembly.TableLink1116
