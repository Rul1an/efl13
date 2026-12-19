module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0312_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0312
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row312 : TableAt 312 :=
  ⟨EFL64Table.anchors312, EFL64Table.rows312, by decide +kernel, EFL64Table.valid312⟩
private theorem row313 : TableAt 313 :=
  ⟨EFL64Table.anchors313, EFL64Table.rows313, by decide +kernel, EFL64Table.valid313⟩
private theorem row314 : TableAt 314 :=
  ⟨EFL64Table.anchors314, EFL64Table.rows314, by decide +kernel, EFL64Table.valid314⟩
private theorem row315 : TableAt 315 :=
  ⟨EFL64Table.anchors315, EFL64Table.rows315, by decide +kernel, EFL64Table.valid315⟩
private theorem row316 : TableAt 316 :=
  ⟨EFL64Table.anchors316, EFL64Table.rows316, by decide +kernel, EFL64Table.valid316⟩
private theorem row317 : TableAt 317 :=
  ⟨EFL64Table.anchors317, EFL64Table.rows317, by decide +kernel, EFL64Table.valid317⟩
private theorem row318 : TableAt 318 :=
  ⟨EFL64Table.anchors318, EFL64Table.rows318, by decide +kernel, EFL64Table.valid318⟩
private theorem row319 : TableAt 319 :=
  ⟨EFL64Table.anchors319, EFL64Table.rows319, by decide +kernel, EFL64Table.valid319⟩
private theorem row320 : TableAt 320 :=
  ⟨EFL64Table.anchors320, EFL64Table.rows320, by decide +kernel, EFL64Table.valid320⟩
private theorem row321 : TableAt 321 :=
  ⟨EFL64Table.anchors321, EFL64Table.rows321, by decide +kernel, EFL64Table.valid321⟩
private theorem row322 : TableAt 322 :=
  ⟨EFL64Table.anchors322, EFL64Table.rows322, by decide +kernel, EFL64Table.valid322⟩
private theorem row323 : TableAt 323 :=
  ⟨EFL64Table.anchors323, EFL64Table.rows323, by decide +kernel, EFL64Table.valid323⟩

theorem covered : CoversRange TableAt 312 324 := by
  refine fromOffset (Goal := TableAt) (lo := 312) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row312
  · exact row313
  · exact row314
  · exact row315
  · exact row316
  · exact row317
  · exact row318
  · exact row319
  · exact row320
  · exact row321
  · exact row322
  · exact row323

end EFL64Assembly.TableLink0312
