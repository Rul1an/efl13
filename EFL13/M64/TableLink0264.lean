module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0264_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0264
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row264 : TableAt 264 :=
  ⟨EFL64Table.anchors264, EFL64Table.rows264, by decide +kernel, EFL64Table.valid264⟩
private theorem row265 : TableAt 265 :=
  ⟨EFL64Table.anchors265, EFL64Table.rows265, by decide +kernel, EFL64Table.valid265⟩
private theorem row266 : TableAt 266 :=
  ⟨EFL64Table.anchors266, EFL64Table.rows266, by decide +kernel, EFL64Table.valid266⟩
private theorem row267 : TableAt 267 :=
  ⟨EFL64Table.anchors267, EFL64Table.rows267, by decide +kernel, EFL64Table.valid267⟩
private theorem row268 : TableAt 268 :=
  ⟨EFL64Table.anchors268, EFL64Table.rows268, by decide +kernel, EFL64Table.valid268⟩
private theorem row269 : TableAt 269 :=
  ⟨EFL64Table.anchors269, EFL64Table.rows269, by decide +kernel, EFL64Table.valid269⟩
private theorem row270 : TableAt 270 :=
  ⟨EFL64Table.anchors270, EFL64Table.rows270, by decide +kernel, EFL64Table.valid270⟩
private theorem row271 : TableAt 271 :=
  ⟨EFL64Table.anchors271, EFL64Table.rows271, by decide +kernel, EFL64Table.valid271⟩
private theorem row272 : TableAt 272 :=
  ⟨EFL64Table.anchors272, EFL64Table.rows272, by decide +kernel, EFL64Table.valid272⟩
private theorem row273 : TableAt 273 :=
  ⟨EFL64Table.anchors273, EFL64Table.rows273, by decide +kernel, EFL64Table.valid273⟩
private theorem row274 : TableAt 274 :=
  ⟨EFL64Table.anchors274, EFL64Table.rows274, by decide +kernel, EFL64Table.valid274⟩
private theorem row275 : TableAt 275 :=
  ⟨EFL64Table.anchors275, EFL64Table.rows275, by decide +kernel, EFL64Table.valid275⟩

theorem covered : CoversRange TableAt 264 276 := by
  refine fromOffset (Goal := TableAt) (lo := 264) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row264
  · exact row265
  · exact row266
  · exact row267
  · exact row268
  · exact row269
  · exact row270
  · exact row271
  · exact row272
  · exact row273
  · exact row274
  · exact row275

end EFL64Assembly.TableLink0264
