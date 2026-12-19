module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1020_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1020
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1020 : TableAt 1020 :=
  ⟨EFL64Table.anchors1020, EFL64Table.rows1020, by decide +kernel, EFL64Table.valid1020⟩
private theorem row1021 : TableAt 1021 :=
  ⟨EFL64Table.anchors1021, EFL64Table.rows1021, by decide +kernel, EFL64Table.valid1021⟩
private theorem row1022 : TableAt 1022 :=
  ⟨EFL64Table.anchors1022, EFL64Table.rows1022, by decide +kernel, EFL64Table.valid1022⟩
private theorem row1023 : TableAt 1023 :=
  ⟨EFL64Table.anchors1023, EFL64Table.rows1023, by decide +kernel, EFL64Table.valid1023⟩
private theorem row1024 : TableAt 1024 :=
  ⟨EFL64Table.anchors1024, EFL64Table.rows1024, by decide +kernel, EFL64Table.valid1024⟩
private theorem row1025 : TableAt 1025 :=
  ⟨EFL64Table.anchors1025, EFL64Table.rows1025, by decide +kernel, EFL64Table.valid1025⟩
private theorem row1026 : TableAt 1026 :=
  ⟨EFL64Table.anchors1026, EFL64Table.rows1026, by decide +kernel, EFL64Table.valid1026⟩
private theorem row1027 : TableAt 1027 :=
  ⟨EFL64Table.anchors1027, EFL64Table.rows1027, by decide +kernel, EFL64Table.valid1027⟩
private theorem row1028 : TableAt 1028 :=
  ⟨EFL64Table.anchors1028, EFL64Table.rows1028, by decide +kernel, EFL64Table.valid1028⟩
private theorem row1029 : TableAt 1029 :=
  ⟨EFL64Table.anchors1029, EFL64Table.rows1029, by decide +kernel, EFL64Table.valid1029⟩
private theorem row1030 : TableAt 1030 :=
  ⟨EFL64Table.anchors1030, EFL64Table.rows1030, by decide +kernel, EFL64Table.valid1030⟩
private theorem row1031 : TableAt 1031 :=
  ⟨EFL64Table.anchors1031, EFL64Table.rows1031, by decide +kernel, EFL64Table.valid1031⟩

theorem covered : CoversRange TableAt 1020 1032 := by
  refine fromOffset (Goal := TableAt) (lo := 1020) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1020
  · exact row1021
  · exact row1022
  · exact row1023
  · exact row1024
  · exact row1025
  · exact row1026
  · exact row1027
  · exact row1028
  · exact row1029
  · exact row1030
  · exact row1031

end EFL64Assembly.TableLink1020
