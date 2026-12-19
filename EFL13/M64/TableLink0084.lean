module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0084_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0084
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row84 : TableAt 84 :=
  ⟨EFL64Table.anchors84, EFL64Table.rows84, by decide +kernel, EFL64Table.valid84⟩
private theorem row85 : TableAt 85 :=
  ⟨EFL64Table.anchors85, EFL64Table.rows85, by decide +kernel, EFL64Table.valid85⟩
private theorem row86 : TableAt 86 :=
  ⟨EFL64Table.anchors86, EFL64Table.rows86, by decide +kernel, EFL64Table.valid86⟩
private theorem row87 : TableAt 87 :=
  ⟨EFL64Table.anchors87, EFL64Table.rows87, by decide +kernel, EFL64Table.valid87⟩
private theorem row88 : TableAt 88 :=
  ⟨EFL64Table.anchors88, EFL64Table.rows88, by decide +kernel, EFL64Table.valid88⟩
private theorem row89 : TableAt 89 :=
  ⟨EFL64Table.anchors89, EFL64Table.rows89, by decide +kernel, EFL64Table.valid89⟩
private theorem row90 : TableAt 90 :=
  ⟨EFL64Table.anchors90, EFL64Table.rows90, by decide +kernel, EFL64Table.valid90⟩
private theorem row91 : TableAt 91 :=
  ⟨EFL64Table.anchors91, EFL64Table.rows91, by decide +kernel, EFL64Table.valid91⟩
private theorem row92 : TableAt 92 :=
  ⟨EFL64Table.anchors92, EFL64Table.rows92, by decide +kernel, EFL64Table.valid92⟩
private theorem row93 : TableAt 93 :=
  ⟨EFL64Table.anchors93, EFL64Table.rows93, by decide +kernel, EFL64Table.valid93⟩
private theorem row94 : TableAt 94 :=
  ⟨EFL64Table.anchors94, EFL64Table.rows94, by decide +kernel, EFL64Table.valid94⟩
private theorem row95 : TableAt 95 :=
  ⟨EFL64Table.anchors95, EFL64Table.rows95, by decide +kernel, EFL64Table.valid95⟩

theorem covered : CoversRange TableAt 84 96 := by
  refine fromOffset (Goal := TableAt) (lo := 84) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95

end EFL64Assembly.TableLink0084
