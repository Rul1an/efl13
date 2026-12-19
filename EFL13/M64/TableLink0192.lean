module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0192_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0192
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row192 : TableAt 192 :=
  ⟨EFL64Table.anchors192, EFL64Table.rows192, by decide +kernel, EFL64Table.valid192⟩
private theorem row193 : TableAt 193 :=
  ⟨EFL64Table.anchors193, EFL64Table.rows193, by decide +kernel, EFL64Table.valid193⟩
private theorem row194 : TableAt 194 :=
  ⟨EFL64Table.anchors194, EFL64Table.rows194, by decide +kernel, EFL64Table.valid194⟩
private theorem row195 : TableAt 195 :=
  ⟨EFL64Table.anchors195, EFL64Table.rows195, by decide +kernel, EFL64Table.valid195⟩
private theorem row196 : TableAt 196 :=
  ⟨EFL64Table.anchors196, EFL64Table.rows196, by decide +kernel, EFL64Table.valid196⟩
private theorem row197 : TableAt 197 :=
  ⟨EFL64Table.anchors197, EFL64Table.rows197, by decide +kernel, EFL64Table.valid197⟩
private theorem row198 : TableAt 198 :=
  ⟨EFL64Table.anchors198, EFL64Table.rows198, by decide +kernel, EFL64Table.valid198⟩
private theorem row199 : TableAt 199 :=
  ⟨EFL64Table.anchors199, EFL64Table.rows199, by decide +kernel, EFL64Table.valid199⟩
private theorem row200 : TableAt 200 :=
  ⟨EFL64Table.anchors200, EFL64Table.rows200, by decide +kernel, EFL64Table.valid200⟩
private theorem row201 : TableAt 201 :=
  ⟨EFL64Table.anchors201, EFL64Table.rows201, by decide +kernel, EFL64Table.valid201⟩
private theorem row202 : TableAt 202 :=
  ⟨EFL64Table.anchors202, EFL64Table.rows202, by decide +kernel, EFL64Table.valid202⟩
private theorem row203 : TableAt 203 :=
  ⟨EFL64Table.anchors203, EFL64Table.rows203, by decide +kernel, EFL64Table.valid203⟩

theorem covered : CoversRange TableAt 192 204 := by
  refine fromOffset (Goal := TableAt) (lo := 192) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row192
  · exact row193
  · exact row194
  · exact row195
  · exact row196
  · exact row197
  · exact row198
  · exact row199
  · exact row200
  · exact row201
  · exact row202
  · exact row203

end EFL64Assembly.TableLink0192
