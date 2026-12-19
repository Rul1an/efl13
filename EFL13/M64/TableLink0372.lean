module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0372_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0372
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row372 : TableAt 372 :=
  ⟨EFL64Table.anchors372, EFL64Table.rows372, by decide +kernel, EFL64Table.valid372⟩
private theorem row373 : TableAt 373 :=
  ⟨EFL64Table.anchors373, EFL64Table.rows373, by decide +kernel, EFL64Table.valid373⟩
private theorem row374 : TableAt 374 :=
  ⟨EFL64Table.anchors374, EFL64Table.rows374, by decide +kernel, EFL64Table.valid374⟩
private theorem row375 : TableAt 375 :=
  ⟨EFL64Table.anchors375, EFL64Table.rows375, by decide +kernel, EFL64Table.valid375⟩
private theorem row376 : TableAt 376 :=
  ⟨EFL64Table.anchors376, EFL64Table.rows376, by decide +kernel, EFL64Table.valid376⟩
private theorem row377 : TableAt 377 :=
  ⟨EFL64Table.anchors377, EFL64Table.rows377, by decide +kernel, EFL64Table.valid377⟩
private theorem row378 : TableAt 378 :=
  ⟨EFL64Table.anchors378, EFL64Table.rows378, by decide +kernel, EFL64Table.valid378⟩
private theorem row379 : TableAt 379 :=
  ⟨EFL64Table.anchors379, EFL64Table.rows379, by decide +kernel, EFL64Table.valid379⟩
private theorem row380 : TableAt 380 :=
  ⟨EFL64Table.anchors380, EFL64Table.rows380, by decide +kernel, EFL64Table.valid380⟩
private theorem row381 : TableAt 381 :=
  ⟨EFL64Table.anchors381, EFL64Table.rows381, by decide +kernel, EFL64Table.valid381⟩
private theorem row382 : TableAt 382 :=
  ⟨EFL64Table.anchors382, EFL64Table.rows382, by decide +kernel, EFL64Table.valid382⟩
private theorem row383 : TableAt 383 :=
  ⟨EFL64Table.anchors383, EFL64Table.rows383, by decide +kernel, EFL64Table.valid383⟩

theorem covered : CoversRange TableAt 372 384 := by
  refine fromOffset (Goal := TableAt) (lo := 372) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row372
  · exact row373
  · exact row374
  · exact row375
  · exact row376
  · exact row377
  · exact row378
  · exact row379
  · exact row380
  · exact row381
  · exact row382
  · exact row383

end EFL64Assembly.TableLink0372
