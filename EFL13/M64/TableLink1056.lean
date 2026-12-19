module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1056_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1056
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1056 : TableAt 1056 :=
  ⟨EFL64Table.anchors1056, EFL64Table.rows1056, by decide +kernel, EFL64Table.valid1056⟩
private theorem row1057 : TableAt 1057 :=
  ⟨EFL64Table.anchors1057, EFL64Table.rows1057, by decide +kernel, EFL64Table.valid1057⟩
private theorem row1058 : TableAt 1058 :=
  ⟨EFL64Table.anchors1058, EFL64Table.rows1058, by decide +kernel, EFL64Table.valid1058⟩
private theorem row1059 : TableAt 1059 :=
  ⟨EFL64Table.anchors1059, EFL64Table.rows1059, by decide +kernel, EFL64Table.valid1059⟩
private theorem row1060 : TableAt 1060 :=
  ⟨EFL64Table.anchors1060, EFL64Table.rows1060, by decide +kernel, EFL64Table.valid1060⟩
private theorem row1061 : TableAt 1061 :=
  ⟨EFL64Table.anchors1061, EFL64Table.rows1061, by decide +kernel, EFL64Table.valid1061⟩
private theorem row1062 : TableAt 1062 :=
  ⟨EFL64Table.anchors1062, EFL64Table.rows1062, by decide +kernel, EFL64Table.valid1062⟩
private theorem row1063 : TableAt 1063 :=
  ⟨EFL64Table.anchors1063, EFL64Table.rows1063, by decide +kernel, EFL64Table.valid1063⟩
private theorem row1064 : TableAt 1064 :=
  ⟨EFL64Table.anchors1064, EFL64Table.rows1064, by decide +kernel, EFL64Table.valid1064⟩
private theorem row1065 : TableAt 1065 :=
  ⟨EFL64Table.anchors1065, EFL64Table.rows1065, by decide +kernel, EFL64Table.valid1065⟩
private theorem row1066 : TableAt 1066 :=
  ⟨EFL64Table.anchors1066, EFL64Table.rows1066, by decide +kernel, EFL64Table.valid1066⟩
private theorem row1067 : TableAt 1067 :=
  ⟨EFL64Table.anchors1067, EFL64Table.rows1067, by decide +kernel, EFL64Table.valid1067⟩

theorem covered : CoversRange TableAt 1056 1068 := by
  refine fromOffset (Goal := TableAt) (lo := 1056) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1056
  · exact row1057
  · exact row1058
  · exact row1059
  · exact row1060
  · exact row1061
  · exact row1062
  · exact row1063
  · exact row1064
  · exact row1065
  · exact row1066
  · exact row1067

end EFL64Assembly.TableLink1056
