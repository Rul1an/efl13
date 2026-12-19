module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0972_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0972
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row972 : TableAt 972 :=
  ⟨EFL64Table.anchors972, EFL64Table.rows972, by decide +kernel, EFL64Table.valid972⟩
private theorem row973 : TableAt 973 :=
  ⟨EFL64Table.anchors973, EFL64Table.rows973, by decide +kernel, EFL64Table.valid973⟩
private theorem row974 : TableAt 974 :=
  ⟨EFL64Table.anchors974, EFL64Table.rows974, by decide +kernel, EFL64Table.valid974⟩
private theorem row975 : TableAt 975 :=
  ⟨EFL64Table.anchors975, EFL64Table.rows975, by decide +kernel, EFL64Table.valid975⟩
private theorem row976 : TableAt 976 :=
  ⟨EFL64Table.anchors976, EFL64Table.rows976, by decide +kernel, EFL64Table.valid976⟩
private theorem row977 : TableAt 977 :=
  ⟨EFL64Table.anchors977, EFL64Table.rows977, by decide +kernel, EFL64Table.valid977⟩
private theorem row978 : TableAt 978 :=
  ⟨EFL64Table.anchors978, EFL64Table.rows978, by decide +kernel, EFL64Table.valid978⟩
private theorem row979 : TableAt 979 :=
  ⟨EFL64Table.anchors979, EFL64Table.rows979, by decide +kernel, EFL64Table.valid979⟩
private theorem row980 : TableAt 980 :=
  ⟨EFL64Table.anchors980, EFL64Table.rows980, by decide +kernel, EFL64Table.valid980⟩
private theorem row981 : TableAt 981 :=
  ⟨EFL64Table.anchors981, EFL64Table.rows981, by decide +kernel, EFL64Table.valid981⟩
private theorem row982 : TableAt 982 :=
  ⟨EFL64Table.anchors982, EFL64Table.rows982, by decide +kernel, EFL64Table.valid982⟩
private theorem row983 : TableAt 983 :=
  ⟨EFL64Table.anchors983, EFL64Table.rows983, by decide +kernel, EFL64Table.valid983⟩

theorem covered : CoversRange TableAt 972 984 := by
  refine fromOffset (Goal := TableAt) (lo := 972) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row972
  · exact row973
  · exact row974
  · exact row975
  · exact row976
  · exact row977
  · exact row978
  · exact row979
  · exact row980
  · exact row981
  · exact row982
  · exact row983

end EFL64Assembly.TableLink0972
