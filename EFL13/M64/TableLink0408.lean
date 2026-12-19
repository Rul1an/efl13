module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0408_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0408
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row408 : TableAt 408 :=
  ⟨EFL64Table.anchors408, EFL64Table.rows408, by decide +kernel, EFL64Table.valid408⟩
private theorem row409 : TableAt 409 :=
  ⟨EFL64Table.anchors409, EFL64Table.rows409, by decide +kernel, EFL64Table.valid409⟩
private theorem row410 : TableAt 410 :=
  ⟨EFL64Table.anchors410, EFL64Table.rows410, by decide +kernel, EFL64Table.valid410⟩
private theorem row411 : TableAt 411 :=
  ⟨EFL64Table.anchors411, EFL64Table.rows411, by decide +kernel, EFL64Table.valid411⟩
private theorem row412 : TableAt 412 :=
  ⟨EFL64Table.anchors412, EFL64Table.rows412, by decide +kernel, EFL64Table.valid412⟩
private theorem row413 : TableAt 413 :=
  ⟨EFL64Table.anchors413, EFL64Table.rows413, by decide +kernel, EFL64Table.valid413⟩
private theorem row414 : TableAt 414 :=
  ⟨EFL64Table.anchors414, EFL64Table.rows414, by decide +kernel, EFL64Table.valid414⟩
private theorem row415 : TableAt 415 :=
  ⟨EFL64Table.anchors415, EFL64Table.rows415, by decide +kernel, EFL64Table.valid415⟩
private theorem row416 : TableAt 416 :=
  ⟨EFL64Table.anchors416, EFL64Table.rows416, by decide +kernel, EFL64Table.valid416⟩
private theorem row417 : TableAt 417 :=
  ⟨EFL64Table.anchors417, EFL64Table.rows417, by decide +kernel, EFL64Table.valid417⟩
private theorem row418 : TableAt 418 :=
  ⟨EFL64Table.anchors418, EFL64Table.rows418, by decide +kernel, EFL64Table.valid418⟩
private theorem row419 : TableAt 419 :=
  ⟨EFL64Table.anchors419, EFL64Table.rows419, by decide +kernel, EFL64Table.valid419⟩

theorem covered : CoversRange TableAt 408 420 := by
  refine fromOffset (Goal := TableAt) (lo := 408) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row408
  · exact row409
  · exact row410
  · exact row411
  · exact row412
  · exact row413
  · exact row414
  · exact row415
  · exact row416
  · exact row417
  · exact row418
  · exact row419

end EFL64Assembly.TableLink0408
