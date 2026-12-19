module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0120_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0120
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row120 : TableAt 120 :=
  ⟨EFL64Table.anchors120, EFL64Table.rows120, by decide +kernel, EFL64Table.valid120⟩
private theorem row121 : TableAt 121 :=
  ⟨EFL64Table.anchors121, EFL64Table.rows121, by decide +kernel, EFL64Table.valid121⟩
private theorem row122 : TableAt 122 :=
  ⟨EFL64Table.anchors122, EFL64Table.rows122, by decide +kernel, EFL64Table.valid122⟩
private theorem row123 : TableAt 123 :=
  ⟨EFL64Table.anchors123, EFL64Table.rows123, by decide +kernel, EFL64Table.valid123⟩
private theorem row124 : TableAt 124 :=
  ⟨EFL64Table.anchors124, EFL64Table.rows124, by decide +kernel, EFL64Table.valid124⟩
private theorem row125 : TableAt 125 :=
  ⟨EFL64Table.anchors125, EFL64Table.rows125, by decide +kernel, EFL64Table.valid125⟩
private theorem row126 : TableAt 126 :=
  ⟨EFL64Table.anchors126, EFL64Table.rows126, by decide +kernel, EFL64Table.valid126⟩
private theorem row127 : TableAt 127 :=
  ⟨EFL64Table.anchors127, EFL64Table.rows127, by decide +kernel, EFL64Table.valid127⟩
private theorem row128 : TableAt 128 :=
  ⟨EFL64Table.anchors128, EFL64Table.rows128, by decide +kernel, EFL64Table.valid128⟩
private theorem row129 : TableAt 129 :=
  ⟨EFL64Table.anchors129, EFL64Table.rows129, by decide +kernel, EFL64Table.valid129⟩
private theorem row130 : TableAt 130 :=
  ⟨EFL64Table.anchors130, EFL64Table.rows130, by decide +kernel, EFL64Table.valid130⟩
private theorem row131 : TableAt 131 :=
  ⟨EFL64Table.anchors131, EFL64Table.rows131, by decide +kernel, EFL64Table.valid131⟩

theorem covered : CoversRange TableAt 120 132 := by
  refine fromOffset (Goal := TableAt) (lo := 120) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127
  · exact row128
  · exact row129
  · exact row130
  · exact row131

end EFL64Assembly.TableLink0120
