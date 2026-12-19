module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0552_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0552
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row552 : TableAt 552 :=
  ⟨EFL64Table.anchors552, EFL64Table.rows552, by decide +kernel, EFL64Table.valid552⟩
private theorem row553 : TableAt 553 :=
  ⟨EFL64Table.anchors553, EFL64Table.rows553, by decide +kernel, EFL64Table.valid553⟩
private theorem row554 : TableAt 554 :=
  ⟨EFL64Table.anchors554, EFL64Table.rows554, by decide +kernel, EFL64Table.valid554⟩
private theorem row555 : TableAt 555 :=
  ⟨EFL64Table.anchors555, EFL64Table.rows555, by decide +kernel, EFL64Table.valid555⟩
private theorem row556 : TableAt 556 :=
  ⟨EFL64Table.anchors556, EFL64Table.rows556, by decide +kernel, EFL64Table.valid556⟩
private theorem row557 : TableAt 557 :=
  ⟨EFL64Table.anchors557, EFL64Table.rows557, by decide +kernel, EFL64Table.valid557⟩
private theorem row558 : TableAt 558 :=
  ⟨EFL64Table.anchors558, EFL64Table.rows558, by decide +kernel, EFL64Table.valid558⟩
private theorem row559 : TableAt 559 :=
  ⟨EFL64Table.anchors559, EFL64Table.rows559, by decide +kernel, EFL64Table.valid559⟩
private theorem row560 : TableAt 560 :=
  ⟨EFL64Table.anchors560, EFL64Table.rows560, by decide +kernel, EFL64Table.valid560⟩
private theorem row561 : TableAt 561 :=
  ⟨EFL64Table.anchors561, EFL64Table.rows561, by decide +kernel, EFL64Table.valid561⟩
private theorem row562 : TableAt 562 :=
  ⟨EFL64Table.anchors562, EFL64Table.rows562, by decide +kernel, EFL64Table.valid562⟩
private theorem row563 : TableAt 563 :=
  ⟨EFL64Table.anchors563, EFL64Table.rows563, by decide +kernel, EFL64Table.valid563⟩

theorem covered : CoversRange TableAt 552 564 := by
  refine fromOffset (Goal := TableAt) (lo := 552) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row552
  · exact row553
  · exact row554
  · exact row555
  · exact row556
  · exact row557
  · exact row558
  · exact row559
  · exact row560
  · exact row561
  · exact row562
  · exact row563

end EFL64Assembly.TableLink0552
