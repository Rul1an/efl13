module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0252_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0252
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row252 : TableAt 252 :=
  ⟨EFL64Table.anchors252, EFL64Table.rows252, by decide +kernel, EFL64Table.valid252⟩
private theorem row253 : TableAt 253 :=
  ⟨EFL64Table.anchors253, EFL64Table.rows253, by decide +kernel, EFL64Table.valid253⟩
private theorem row254 : TableAt 254 :=
  ⟨EFL64Table.anchors254, EFL64Table.rows254, by decide +kernel, EFL64Table.valid254⟩
private theorem row255 : TableAt 255 :=
  ⟨EFL64Table.anchors255, EFL64Table.rows255, by decide +kernel, EFL64Table.valid255⟩
private theorem row256 : TableAt 256 :=
  ⟨EFL64Table.anchors256, EFL64Table.rows256, by decide +kernel, EFL64Table.valid256⟩
private theorem row257 : TableAt 257 :=
  ⟨EFL64Table.anchors257, EFL64Table.rows257, by decide +kernel, EFL64Table.valid257⟩
private theorem row258 : TableAt 258 :=
  ⟨EFL64Table.anchors258, EFL64Table.rows258, by decide +kernel, EFL64Table.valid258⟩
private theorem row259 : TableAt 259 :=
  ⟨EFL64Table.anchors259, EFL64Table.rows259, by decide +kernel, EFL64Table.valid259⟩
private theorem row260 : TableAt 260 :=
  ⟨EFL64Table.anchors260, EFL64Table.rows260, by decide +kernel, EFL64Table.valid260⟩
private theorem row261 : TableAt 261 :=
  ⟨EFL64Table.anchors261, EFL64Table.rows261, by decide +kernel, EFL64Table.valid261⟩
private theorem row262 : TableAt 262 :=
  ⟨EFL64Table.anchors262, EFL64Table.rows262, by decide +kernel, EFL64Table.valid262⟩
private theorem row263 : TableAt 263 :=
  ⟨EFL64Table.anchors263, EFL64Table.rows263, by decide +kernel, EFL64Table.valid263⟩

theorem covered : CoversRange TableAt 252 264 := by
  refine fromOffset (Goal := TableAt) (lo := 252) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row252
  · exact row253
  · exact row254
  · exact row255
  · exact row256
  · exact row257
  · exact row258
  · exact row259
  · exact row260
  · exact row261
  · exact row262
  · exact row263

end EFL64Assembly.TableLink0252
