module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1032_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1032
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1032 : TableAt 1032 :=
  ⟨EFL64Table.anchors1032, EFL64Table.rows1032, by decide +kernel, EFL64Table.valid1032⟩
private theorem row1033 : TableAt 1033 :=
  ⟨EFL64Table.anchors1033, EFL64Table.rows1033, by decide +kernel, EFL64Table.valid1033⟩
private theorem row1034 : TableAt 1034 :=
  ⟨EFL64Table.anchors1034, EFL64Table.rows1034, by decide +kernel, EFL64Table.valid1034⟩
private theorem row1035 : TableAt 1035 :=
  ⟨EFL64Table.anchors1035, EFL64Table.rows1035, by decide +kernel, EFL64Table.valid1035⟩
private theorem row1036 : TableAt 1036 :=
  ⟨EFL64Table.anchors1036, EFL64Table.rows1036, by decide +kernel, EFL64Table.valid1036⟩
private theorem row1037 : TableAt 1037 :=
  ⟨EFL64Table.anchors1037, EFL64Table.rows1037, by decide +kernel, EFL64Table.valid1037⟩
private theorem row1038 : TableAt 1038 :=
  ⟨EFL64Table.anchors1038, EFL64Table.rows1038, by decide +kernel, EFL64Table.valid1038⟩
private theorem row1039 : TableAt 1039 :=
  ⟨EFL64Table.anchors1039, EFL64Table.rows1039, by decide +kernel, EFL64Table.valid1039⟩
private theorem row1040 : TableAt 1040 :=
  ⟨EFL64Table.anchors1040, EFL64Table.rows1040, by decide +kernel, EFL64Table.valid1040⟩
private theorem row1041 : TableAt 1041 :=
  ⟨EFL64Table.anchors1041, EFL64Table.rows1041, by decide +kernel, EFL64Table.valid1041⟩
private theorem row1042 : TableAt 1042 :=
  ⟨EFL64Table.anchors1042, EFL64Table.rows1042, by decide +kernel, EFL64Table.valid1042⟩
private theorem row1043 : TableAt 1043 :=
  ⟨EFL64Table.anchors1043, EFL64Table.rows1043, by decide +kernel, EFL64Table.valid1043⟩

theorem covered : CoversRange TableAt 1032 1044 := by
  refine fromOffset (Goal := TableAt) (lo := 1032) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1032
  · exact row1033
  · exact row1034
  · exact row1035
  · exact row1036
  · exact row1037
  · exact row1038
  · exact row1039
  · exact row1040
  · exact row1041
  · exact row1042
  · exact row1043

end EFL64Assembly.TableLink1032
