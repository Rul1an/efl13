module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1140_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1140
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1140 : TableAt 1140 :=
  ⟨EFL64Table.anchors1140, EFL64Table.rows1140, by decide +kernel, EFL64Table.valid1140⟩
private theorem row1141 : TableAt 1141 :=
  ⟨EFL64Table.anchors1141, EFL64Table.rows1141, by decide +kernel, EFL64Table.valid1141⟩
private theorem row1142 : TableAt 1142 :=
  ⟨EFL64Table.anchors1142, EFL64Table.rows1142, by decide +kernel, EFL64Table.valid1142⟩
private theorem row1143 : TableAt 1143 :=
  ⟨EFL64Table.anchors1143, EFL64Table.rows1143, by decide +kernel, EFL64Table.valid1143⟩
private theorem row1144 : TableAt 1144 :=
  ⟨EFL64Table.anchors1144, EFL64Table.rows1144, by decide +kernel, EFL64Table.valid1144⟩
private theorem row1145 : TableAt 1145 :=
  ⟨EFL64Table.anchors1145, EFL64Table.rows1145, by decide +kernel, EFL64Table.valid1145⟩
private theorem row1146 : TableAt 1146 :=
  ⟨EFL64Table.anchors1146, EFL64Table.rows1146, by decide +kernel, EFL64Table.valid1146⟩
private theorem row1147 : TableAt 1147 :=
  ⟨EFL64Table.anchors1147, EFL64Table.rows1147, by decide +kernel, EFL64Table.valid1147⟩
private theorem row1148 : TableAt 1148 :=
  ⟨EFL64Table.anchors1148, EFL64Table.rows1148, by decide +kernel, EFL64Table.valid1148⟩
private theorem row1149 : TableAt 1149 :=
  ⟨EFL64Table.anchors1149, EFL64Table.rows1149, by decide +kernel, EFL64Table.valid1149⟩
private theorem row1150 : TableAt 1150 :=
  ⟨EFL64Table.anchors1150, EFL64Table.rows1150, by decide +kernel, EFL64Table.valid1150⟩
private theorem row1151 : TableAt 1151 :=
  ⟨EFL64Table.anchors1151, EFL64Table.rows1151, by decide +kernel, EFL64Table.valid1151⟩

theorem covered : CoversRange TableAt 1140 1152 := by
  refine fromOffset (Goal := TableAt) (lo := 1140) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1140
  · exact row1141
  · exact row1142
  · exact row1143
  · exact row1144
  · exact row1145
  · exact row1146
  · exact row1147
  · exact row1148
  · exact row1149
  · exact row1150
  · exact row1151

end EFL64Assembly.TableLink1140
