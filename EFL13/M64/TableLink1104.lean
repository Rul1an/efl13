module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1104_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1104
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1104 : TableAt 1104 :=
  ⟨EFL64Table.anchors1104, EFL64Table.rows1104, by decide +kernel, EFL64Table.valid1104⟩
private theorem row1105 : TableAt 1105 :=
  ⟨EFL64Table.anchors1105, EFL64Table.rows1105, by decide +kernel, EFL64Table.valid1105⟩
private theorem row1106 : TableAt 1106 :=
  ⟨EFL64Table.anchors1106, EFL64Table.rows1106, by decide +kernel, EFL64Table.valid1106⟩
private theorem row1107 : TableAt 1107 :=
  ⟨EFL64Table.anchors1107, EFL64Table.rows1107, by decide +kernel, EFL64Table.valid1107⟩
private theorem row1108 : TableAt 1108 :=
  ⟨EFL64Table.anchors1108, EFL64Table.rows1108, by decide +kernel, EFL64Table.valid1108⟩
private theorem row1109 : TableAt 1109 :=
  ⟨EFL64Table.anchors1109, EFL64Table.rows1109, by decide +kernel, EFL64Table.valid1109⟩
private theorem row1110 : TableAt 1110 :=
  ⟨EFL64Table.anchors1110, EFL64Table.rows1110, by decide +kernel, EFL64Table.valid1110⟩
private theorem row1111 : TableAt 1111 :=
  ⟨EFL64Table.anchors1111, EFL64Table.rows1111, by decide +kernel, EFL64Table.valid1111⟩
private theorem row1112 : TableAt 1112 :=
  ⟨EFL64Table.anchors1112, EFL64Table.rows1112, by decide +kernel, EFL64Table.valid1112⟩
private theorem row1113 : TableAt 1113 :=
  ⟨EFL64Table.anchors1113, EFL64Table.rows1113, by decide +kernel, EFL64Table.valid1113⟩
private theorem row1114 : TableAt 1114 :=
  ⟨EFL64Table.anchors1114, EFL64Table.rows1114, by decide +kernel, EFL64Table.valid1114⟩
private theorem row1115 : TableAt 1115 :=
  ⟨EFL64Table.anchors1115, EFL64Table.rows1115, by decide +kernel, EFL64Table.valid1115⟩

theorem covered : CoversRange TableAt 1104 1116 := by
  refine fromOffset (Goal := TableAt) (lo := 1104) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1104
  · exact row1105
  · exact row1106
  · exact row1107
  · exact row1108
  · exact row1109
  · exact row1110
  · exact row1111
  · exact row1112
  · exact row1113
  · exact row1114
  · exact row1115

end EFL64Assembly.TableLink1104
