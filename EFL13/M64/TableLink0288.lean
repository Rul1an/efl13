module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0288_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0288
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row288 : TableAt 288 :=
  ⟨EFL64Table.anchors288, EFL64Table.rows288, by decide +kernel, EFL64Table.valid288⟩
private theorem row289 : TableAt 289 :=
  ⟨EFL64Table.anchors289, EFL64Table.rows289, by decide +kernel, EFL64Table.valid289⟩
private theorem row290 : TableAt 290 :=
  ⟨EFL64Table.anchors290, EFL64Table.rows290, by decide +kernel, EFL64Table.valid290⟩
private theorem row291 : TableAt 291 :=
  ⟨EFL64Table.anchors291, EFL64Table.rows291, by decide +kernel, EFL64Table.valid291⟩
private theorem row292 : TableAt 292 :=
  ⟨EFL64Table.anchors292, EFL64Table.rows292, by decide +kernel, EFL64Table.valid292⟩
private theorem row293 : TableAt 293 :=
  ⟨EFL64Table.anchors293, EFL64Table.rows293, by decide +kernel, EFL64Table.valid293⟩
private theorem row294 : TableAt 294 :=
  ⟨EFL64Table.anchors294, EFL64Table.rows294, by decide +kernel, EFL64Table.valid294⟩
private theorem row295 : TableAt 295 :=
  ⟨EFL64Table.anchors295, EFL64Table.rows295, by decide +kernel, EFL64Table.valid295⟩
private theorem row296 : TableAt 296 :=
  ⟨EFL64Table.anchors296, EFL64Table.rows296, by decide +kernel, EFL64Table.valid296⟩
private theorem row297 : TableAt 297 :=
  ⟨EFL64Table.anchors297, EFL64Table.rows297, by decide +kernel, EFL64Table.valid297⟩
private theorem row298 : TableAt 298 :=
  ⟨EFL64Table.anchors298, EFL64Table.rows298, by decide +kernel, EFL64Table.valid298⟩
private theorem row299 : TableAt 299 :=
  ⟨EFL64Table.anchors299, EFL64Table.rows299, by decide +kernel, EFL64Table.valid299⟩

theorem covered : CoversRange TableAt 288 300 := by
  refine fromOffset (Goal := TableAt) (lo := 288) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row288
  · exact row289
  · exact row290
  · exact row291
  · exact row292
  · exact row293
  · exact row294
  · exact row295
  · exact row296
  · exact row297
  · exact row298
  · exact row299

end EFL64Assembly.TableLink0288
