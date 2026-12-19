module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0456_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0456
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row456 : TableAt 456 :=
  ⟨EFL64Table.anchors456, EFL64Table.rows456, by decide +kernel, EFL64Table.valid456⟩
private theorem row457 : TableAt 457 :=
  ⟨EFL64Table.anchors457, EFL64Table.rows457, by decide +kernel, EFL64Table.valid457⟩
private theorem row458 : TableAt 458 :=
  ⟨EFL64Table.anchors458, EFL64Table.rows458, by decide +kernel, EFL64Table.valid458⟩
private theorem row459 : TableAt 459 :=
  ⟨EFL64Table.anchors459, EFL64Table.rows459, by decide +kernel, EFL64Table.valid459⟩
private theorem row460 : TableAt 460 :=
  ⟨EFL64Table.anchors460, EFL64Table.rows460, by decide +kernel, EFL64Table.valid460⟩
private theorem row461 : TableAt 461 :=
  ⟨EFL64Table.anchors461, EFL64Table.rows461, by decide +kernel, EFL64Table.valid461⟩
private theorem row462 : TableAt 462 :=
  ⟨EFL64Table.anchors462, EFL64Table.rows462, by decide +kernel, EFL64Table.valid462⟩
private theorem row463 : TableAt 463 :=
  ⟨EFL64Table.anchors463, EFL64Table.rows463, by decide +kernel, EFL64Table.valid463⟩
private theorem row464 : TableAt 464 :=
  ⟨EFL64Table.anchors464, EFL64Table.rows464, by decide +kernel, EFL64Table.valid464⟩
private theorem row465 : TableAt 465 :=
  ⟨EFL64Table.anchors465, EFL64Table.rows465, by decide +kernel, EFL64Table.valid465⟩
private theorem row466 : TableAt 466 :=
  ⟨EFL64Table.anchors466, EFL64Table.rows466, by decide +kernel, EFL64Table.valid466⟩
private theorem row467 : TableAt 467 :=
  ⟨EFL64Table.anchors467, EFL64Table.rows467, by decide +kernel, EFL64Table.valid467⟩

theorem covered : CoversRange TableAt 456 468 := by
  refine fromOffset (Goal := TableAt) (lo := 456) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row456
  · exact row457
  · exact row458
  · exact row459
  · exact row460
  · exact row461
  · exact row462
  · exact row463
  · exact row464
  · exact row465
  · exact row466
  · exact row467

end EFL64Assembly.TableLink0456
