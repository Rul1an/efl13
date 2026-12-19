module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0108_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0108
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row108 : TableAt 108 :=
  ⟨EFL64Table.anchors108, EFL64Table.rows108, by decide +kernel, EFL64Table.valid108⟩
private theorem row109 : TableAt 109 :=
  ⟨EFL64Table.anchors109, EFL64Table.rows109, by decide +kernel, EFL64Table.valid109⟩
private theorem row110 : TableAt 110 :=
  ⟨EFL64Table.anchors110, EFL64Table.rows110, by decide +kernel, EFL64Table.valid110⟩
private theorem row111 : TableAt 111 :=
  ⟨EFL64Table.anchors111, EFL64Table.rows111, by decide +kernel, EFL64Table.valid111⟩
private theorem row112 : TableAt 112 :=
  ⟨EFL64Table.anchors112, EFL64Table.rows112, by decide +kernel, EFL64Table.valid112⟩
private theorem row113 : TableAt 113 :=
  ⟨EFL64Table.anchors113, EFL64Table.rows113, by decide +kernel, EFL64Table.valid113⟩
private theorem row114 : TableAt 114 :=
  ⟨EFL64Table.anchors114, EFL64Table.rows114, by decide +kernel, EFL64Table.valid114⟩
private theorem row115 : TableAt 115 :=
  ⟨EFL64Table.anchors115, EFL64Table.rows115, by decide +kernel, EFL64Table.valid115⟩
private theorem row116 : TableAt 116 :=
  ⟨EFL64Table.anchors116, EFL64Table.rows116, by decide +kernel, EFL64Table.valid116⟩
private theorem row117 : TableAt 117 :=
  ⟨EFL64Table.anchors117, EFL64Table.rows117, by decide +kernel, EFL64Table.valid117⟩
private theorem row118 : TableAt 118 :=
  ⟨EFL64Table.anchors118, EFL64Table.rows118, by decide +kernel, EFL64Table.valid118⟩
private theorem row119 : TableAt 119 :=
  ⟨EFL64Table.anchors119, EFL64Table.rows119, by decide +kernel, EFL64Table.valid119⟩

theorem covered : CoversRange TableAt 108 120 := by
  refine fromOffset (Goal := TableAt) (lo := 108) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119

end EFL64Assembly.TableLink0108
