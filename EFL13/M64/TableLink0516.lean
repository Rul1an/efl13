module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0516_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0516
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row516 : TableAt 516 :=
  ⟨EFL64Table.anchors516, EFL64Table.rows516, by decide +kernel, EFL64Table.valid516⟩
private theorem row517 : TableAt 517 :=
  ⟨EFL64Table.anchors517, EFL64Table.rows517, by decide +kernel, EFL64Table.valid517⟩
private theorem row518 : TableAt 518 :=
  ⟨EFL64Table.anchors518, EFL64Table.rows518, by decide +kernel, EFL64Table.valid518⟩
private theorem row519 : TableAt 519 :=
  ⟨EFL64Table.anchors519, EFL64Table.rows519, by decide +kernel, EFL64Table.valid519⟩
private theorem row520 : TableAt 520 :=
  ⟨EFL64Table.anchors520, EFL64Table.rows520, by decide +kernel, EFL64Table.valid520⟩
private theorem row521 : TableAt 521 :=
  ⟨EFL64Table.anchors521, EFL64Table.rows521, by decide +kernel, EFL64Table.valid521⟩
private theorem row522 : TableAt 522 :=
  ⟨EFL64Table.anchors522, EFL64Table.rows522, by decide +kernel, EFL64Table.valid522⟩
private theorem row523 : TableAt 523 :=
  ⟨EFL64Table.anchors523, EFL64Table.rows523, by decide +kernel, EFL64Table.valid523⟩
private theorem row524 : TableAt 524 :=
  ⟨EFL64Table.anchors524, EFL64Table.rows524, by decide +kernel, EFL64Table.valid524⟩
private theorem row525 : TableAt 525 :=
  ⟨EFL64Table.anchors525, EFL64Table.rows525, by decide +kernel, EFL64Table.valid525⟩
private theorem row526 : TableAt 526 :=
  ⟨EFL64Table.anchors526, EFL64Table.rows526, by decide +kernel, EFL64Table.valid526⟩
private theorem row527 : TableAt 527 :=
  ⟨EFL64Table.anchors527, EFL64Table.rows527, by decide +kernel, EFL64Table.valid527⟩

theorem covered : CoversRange TableAt 516 528 := by
  refine fromOffset (Goal := TableAt) (lo := 516) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row516
  · exact row517
  · exact row518
  · exact row519
  · exact row520
  · exact row521
  · exact row522
  · exact row523
  · exact row524
  · exact row525
  · exact row526
  · exact row527

end EFL64Assembly.TableLink0516
