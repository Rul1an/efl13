module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0216_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0216
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row216 : TableAt 216 :=
  ⟨EFL64Table.anchors216, EFL64Table.rows216, by decide +kernel, EFL64Table.valid216⟩
private theorem row217 : TableAt 217 :=
  ⟨EFL64Table.anchors217, EFL64Table.rows217, by decide +kernel, EFL64Table.valid217⟩
private theorem row218 : TableAt 218 :=
  ⟨EFL64Table.anchors218, EFL64Table.rows218, by decide +kernel, EFL64Table.valid218⟩
private theorem row219 : TableAt 219 :=
  ⟨EFL64Table.anchors219, EFL64Table.rows219, by decide +kernel, EFL64Table.valid219⟩
private theorem row220 : TableAt 220 :=
  ⟨EFL64Table.anchors220, EFL64Table.rows220, by decide +kernel, EFL64Table.valid220⟩
private theorem row221 : TableAt 221 :=
  ⟨EFL64Table.anchors221, EFL64Table.rows221, by decide +kernel, EFL64Table.valid221⟩
private theorem row222 : TableAt 222 :=
  ⟨EFL64Table.anchors222, EFL64Table.rows222, by decide +kernel, EFL64Table.valid222⟩
private theorem row223 : TableAt 223 :=
  ⟨EFL64Table.anchors223, EFL64Table.rows223, by decide +kernel, EFL64Table.valid223⟩
private theorem row224 : TableAt 224 :=
  ⟨EFL64Table.anchors224, EFL64Table.rows224, by decide +kernel, EFL64Table.valid224⟩
private theorem row225 : TableAt 225 :=
  ⟨EFL64Table.anchors225, EFL64Table.rows225, by decide +kernel, EFL64Table.valid225⟩
private theorem row226 : TableAt 226 :=
  ⟨EFL64Table.anchors226, EFL64Table.rows226, by decide +kernel, EFL64Table.valid226⟩
private theorem row227 : TableAt 227 :=
  ⟨EFL64Table.anchors227, EFL64Table.rows227, by decide +kernel, EFL64Table.valid227⟩

theorem covered : CoversRange TableAt 216 228 := by
  refine fromOffset (Goal := TableAt) (lo := 216) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row216
  · exact row217
  · exact row218
  · exact row219
  · exact row220
  · exact row221
  · exact row222
  · exact row223
  · exact row224
  · exact row225
  · exact row226
  · exact row227

end EFL64Assembly.TableLink0216
