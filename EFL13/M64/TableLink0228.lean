module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0228_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0228
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row228 : TableAt 228 :=
  ⟨EFL64Table.anchors228, EFL64Table.rows228, by decide +kernel, EFL64Table.valid228⟩
private theorem row229 : TableAt 229 :=
  ⟨EFL64Table.anchors229, EFL64Table.rows229, by decide +kernel, EFL64Table.valid229⟩
private theorem row230 : TableAt 230 :=
  ⟨EFL64Table.anchors230, EFL64Table.rows230, by decide +kernel, EFL64Table.valid230⟩
private theorem row231 : TableAt 231 :=
  ⟨EFL64Table.anchors231, EFL64Table.rows231, by decide +kernel, EFL64Table.valid231⟩
private theorem row232 : TableAt 232 :=
  ⟨EFL64Table.anchors232, EFL64Table.rows232, by decide +kernel, EFL64Table.valid232⟩
private theorem row233 : TableAt 233 :=
  ⟨EFL64Table.anchors233, EFL64Table.rows233, by decide +kernel, EFL64Table.valid233⟩
private theorem row234 : TableAt 234 :=
  ⟨EFL64Table.anchors234, EFL64Table.rows234, by decide +kernel, EFL64Table.valid234⟩
private theorem row235 : TableAt 235 :=
  ⟨EFL64Table.anchors235, EFL64Table.rows235, by decide +kernel, EFL64Table.valid235⟩
private theorem row236 : TableAt 236 :=
  ⟨EFL64Table.anchors236, EFL64Table.rows236, by decide +kernel, EFL64Table.valid236⟩
private theorem row237 : TableAt 237 :=
  ⟨EFL64Table.anchors237, EFL64Table.rows237, by decide +kernel, EFL64Table.valid237⟩
private theorem row238 : TableAt 238 :=
  ⟨EFL64Table.anchors238, EFL64Table.rows238, by decide +kernel, EFL64Table.valid238⟩
private theorem row239 : TableAt 239 :=
  ⟨EFL64Table.anchors239, EFL64Table.rows239, by decide +kernel, EFL64Table.valid239⟩

theorem covered : CoversRange TableAt 228 240 := by
  refine fromOffset (Goal := TableAt) (lo := 228) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row228
  · exact row229
  · exact row230
  · exact row231
  · exact row232
  · exact row233
  · exact row234
  · exact row235
  · exact row236
  · exact row237
  · exact row238
  · exact row239

end EFL64Assembly.TableLink0228
