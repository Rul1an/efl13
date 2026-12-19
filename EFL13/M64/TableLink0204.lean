module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0204_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0204
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row204 : TableAt 204 :=
  ⟨EFL64Table.anchors204, EFL64Table.rows204, by decide +kernel, EFL64Table.valid204⟩
private theorem row205 : TableAt 205 :=
  ⟨EFL64Table.anchors205, EFL64Table.rows205, by decide +kernel, EFL64Table.valid205⟩
private theorem row206 : TableAt 206 :=
  ⟨EFL64Table.anchors206, EFL64Table.rows206, by decide +kernel, EFL64Table.valid206⟩
private theorem row207 : TableAt 207 :=
  ⟨EFL64Table.anchors207, EFL64Table.rows207, by decide +kernel, EFL64Table.valid207⟩
private theorem row208 : TableAt 208 :=
  ⟨EFL64Table.anchors208, EFL64Table.rows208, by decide +kernel, EFL64Table.valid208⟩
private theorem row209 : TableAt 209 :=
  ⟨EFL64Table.anchors209, EFL64Table.rows209, by decide +kernel, EFL64Table.valid209⟩
private theorem row210 : TableAt 210 :=
  ⟨EFL64Table.anchors210, EFL64Table.rows210, by decide +kernel, EFL64Table.valid210⟩
private theorem row211 : TableAt 211 :=
  ⟨EFL64Table.anchors211, EFL64Table.rows211, by decide +kernel, EFL64Table.valid211⟩
private theorem row212 : TableAt 212 :=
  ⟨EFL64Table.anchors212, EFL64Table.rows212, by decide +kernel, EFL64Table.valid212⟩
private theorem row213 : TableAt 213 :=
  ⟨EFL64Table.anchors213, EFL64Table.rows213, by decide +kernel, EFL64Table.valid213⟩
private theorem row214 : TableAt 214 :=
  ⟨EFL64Table.anchors214, EFL64Table.rows214, by decide +kernel, EFL64Table.valid214⟩
private theorem row215 : TableAt 215 :=
  ⟨EFL64Table.anchors215, EFL64Table.rows215, by decide +kernel, EFL64Table.valid215⟩

theorem covered : CoversRange TableAt 204 216 := by
  refine fromOffset (Goal := TableAt) (lo := 204) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row204
  · exact row205
  · exact row206
  · exact row207
  · exact row208
  · exact row209
  · exact row210
  · exact row211
  · exact row212
  · exact row213
  · exact row214
  · exact row215

end EFL64Assembly.TableLink0204
