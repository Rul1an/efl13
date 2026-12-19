module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1044_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1044
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1044 : TableAt 1044 :=
  ⟨EFL64Table.anchors1044, EFL64Table.rows1044, by decide +kernel, EFL64Table.valid1044⟩
private theorem row1045 : TableAt 1045 :=
  ⟨EFL64Table.anchors1045, EFL64Table.rows1045, by decide +kernel, EFL64Table.valid1045⟩
private theorem row1046 : TableAt 1046 :=
  ⟨EFL64Table.anchors1046, EFL64Table.rows1046, by decide +kernel, EFL64Table.valid1046⟩
private theorem row1047 : TableAt 1047 :=
  ⟨EFL64Table.anchors1047, EFL64Table.rows1047, by decide +kernel, EFL64Table.valid1047⟩
private theorem row1048 : TableAt 1048 :=
  ⟨EFL64Table.anchors1048, EFL64Table.rows1048, by decide +kernel, EFL64Table.valid1048⟩
private theorem row1049 : TableAt 1049 :=
  ⟨EFL64Table.anchors1049, EFL64Table.rows1049, by decide +kernel, EFL64Table.valid1049⟩
private theorem row1050 : TableAt 1050 :=
  ⟨EFL64Table.anchors1050, EFL64Table.rows1050, by decide +kernel, EFL64Table.valid1050⟩
private theorem row1051 : TableAt 1051 :=
  ⟨EFL64Table.anchors1051, EFL64Table.rows1051, by decide +kernel, EFL64Table.valid1051⟩
private theorem row1052 : TableAt 1052 :=
  ⟨EFL64Table.anchors1052, EFL64Table.rows1052, by decide +kernel, EFL64Table.valid1052⟩
private theorem row1053 : TableAt 1053 :=
  ⟨EFL64Table.anchors1053, EFL64Table.rows1053, by decide +kernel, EFL64Table.valid1053⟩
private theorem row1054 : TableAt 1054 :=
  ⟨EFL64Table.anchors1054, EFL64Table.rows1054, by decide +kernel, EFL64Table.valid1054⟩
private theorem row1055 : TableAt 1055 :=
  ⟨EFL64Table.anchors1055, EFL64Table.rows1055, by decide +kernel, EFL64Table.valid1055⟩

theorem covered : CoversRange TableAt 1044 1056 := by
  refine fromOffset (Goal := TableAt) (lo := 1044) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1044
  · exact row1045
  · exact row1046
  · exact row1047
  · exact row1048
  · exact row1049
  · exact row1050
  · exact row1051
  · exact row1052
  · exact row1053
  · exact row1054
  · exact row1055

end EFL64Assembly.TableLink1044
