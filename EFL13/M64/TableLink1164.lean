module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1164_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1164
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1164 : TableAt 1164 :=
  ⟨EFL64Table.anchors1164, EFL64Table.rows1164, by decide +kernel, EFL64Table.valid1164⟩
private theorem row1165 : TableAt 1165 :=
  ⟨EFL64Table.anchors1165, EFL64Table.rows1165, by decide +kernel, EFL64Table.valid1165⟩
private theorem row1166 : TableAt 1166 :=
  ⟨EFL64Table.anchors1166, EFL64Table.rows1166, by decide +kernel, EFL64Table.valid1166⟩
private theorem row1167 : TableAt 1167 :=
  ⟨EFL64Table.anchors1167, EFL64Table.rows1167, by decide +kernel, EFL64Table.valid1167⟩
private theorem row1168 : TableAt 1168 :=
  ⟨EFL64Table.anchors1168, EFL64Table.rows1168, by decide +kernel, EFL64Table.valid1168⟩
private theorem row1169 : TableAt 1169 :=
  ⟨EFL64Table.anchors1169, EFL64Table.rows1169, by decide +kernel, EFL64Table.valid1169⟩
private theorem row1170 : TableAt 1170 :=
  ⟨EFL64Table.anchors1170, EFL64Table.rows1170, by decide +kernel, EFL64Table.valid1170⟩
private theorem row1171 : TableAt 1171 :=
  ⟨EFL64Table.anchors1171, EFL64Table.rows1171, by decide +kernel, EFL64Table.valid1171⟩
private theorem row1172 : TableAt 1172 :=
  ⟨EFL64Table.anchors1172, EFL64Table.rows1172, by decide +kernel, EFL64Table.valid1172⟩
private theorem row1173 : TableAt 1173 :=
  ⟨EFL64Table.anchors1173, EFL64Table.rows1173, by decide +kernel, EFL64Table.valid1173⟩
private theorem row1174 : TableAt 1174 :=
  ⟨EFL64Table.anchors1174, EFL64Table.rows1174, by decide +kernel, EFL64Table.valid1174⟩
private theorem row1175 : TableAt 1175 :=
  ⟨EFL64Table.anchors1175, EFL64Table.rows1175, by decide +kernel, EFL64Table.valid1175⟩

theorem covered : CoversRange TableAt 1164 1176 := by
  refine fromOffset (Goal := TableAt) (lo := 1164) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1164
  · exact row1165
  · exact row1166
  · exact row1167
  · exact row1168
  · exact row1169
  · exact row1170
  · exact row1171
  · exact row1172
  · exact row1173
  · exact row1174
  · exact row1175

end EFL64Assembly.TableLink1164
