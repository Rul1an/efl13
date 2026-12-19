module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0396_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0396
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row396 : TableAt 396 :=
  ⟨EFL64Table.anchors396, EFL64Table.rows396, by decide +kernel, EFL64Table.valid396⟩
private theorem row397 : TableAt 397 :=
  ⟨EFL64Table.anchors397, EFL64Table.rows397, by decide +kernel, EFL64Table.valid397⟩
private theorem row398 : TableAt 398 :=
  ⟨EFL64Table.anchors398, EFL64Table.rows398, by decide +kernel, EFL64Table.valid398⟩
private theorem row399 : TableAt 399 :=
  ⟨EFL64Table.anchors399, EFL64Table.rows399, by decide +kernel, EFL64Table.valid399⟩
private theorem row400 : TableAt 400 :=
  ⟨EFL64Table.anchors400, EFL64Table.rows400, by decide +kernel, EFL64Table.valid400⟩
private theorem row401 : TableAt 401 :=
  ⟨EFL64Table.anchors401, EFL64Table.rows401, by decide +kernel, EFL64Table.valid401⟩
private theorem row402 : TableAt 402 :=
  ⟨EFL64Table.anchors402, EFL64Table.rows402, by decide +kernel, EFL64Table.valid402⟩
private theorem row403 : TableAt 403 :=
  ⟨EFL64Table.anchors403, EFL64Table.rows403, by decide +kernel, EFL64Table.valid403⟩
private theorem row404 : TableAt 404 :=
  ⟨EFL64Table.anchors404, EFL64Table.rows404, by decide +kernel, EFL64Table.valid404⟩
private theorem row405 : TableAt 405 :=
  ⟨EFL64Table.anchors405, EFL64Table.rows405, by decide +kernel, EFL64Table.valid405⟩
private theorem row406 : TableAt 406 :=
  ⟨EFL64Table.anchors406, EFL64Table.rows406, by decide +kernel, EFL64Table.valid406⟩
private theorem row407 : TableAt 407 :=
  ⟨EFL64Table.anchors407, EFL64Table.rows407, by decide +kernel, EFL64Table.valid407⟩

theorem covered : CoversRange TableAt 396 408 := by
  refine fromOffset (Goal := TableAt) (lo := 396) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row396
  · exact row397
  · exact row398
  · exact row399
  · exact row400
  · exact row401
  · exact row402
  · exact row403
  · exact row404
  · exact row405
  · exact row406
  · exact row407

end EFL64Assembly.TableLink0396
