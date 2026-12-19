module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0600_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0600
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row600 : TableAt 600 :=
  ⟨EFL64Table.anchors600, EFL64Table.rows600, by decide +kernel, EFL64Table.valid600⟩
private theorem row601 : TableAt 601 :=
  ⟨EFL64Table.anchors601, EFL64Table.rows601, by decide +kernel, EFL64Table.valid601⟩
private theorem row602 : TableAt 602 :=
  ⟨EFL64Table.anchors602, EFL64Table.rows602, by decide +kernel, EFL64Table.valid602⟩
private theorem row603 : TableAt 603 :=
  ⟨EFL64Table.anchors603, EFL64Table.rows603, by decide +kernel, EFL64Table.valid603⟩
private theorem row604 : TableAt 604 :=
  ⟨EFL64Table.anchors604, EFL64Table.rows604, by decide +kernel, EFL64Table.valid604⟩
private theorem row605 : TableAt 605 :=
  ⟨EFL64Table.anchors605, EFL64Table.rows605, by decide +kernel, EFL64Table.valid605⟩
private theorem row606 : TableAt 606 :=
  ⟨EFL64Table.anchors606, EFL64Table.rows606, by decide +kernel, EFL64Table.valid606⟩
private theorem row607 : TableAt 607 :=
  ⟨EFL64Table.anchors607, EFL64Table.rows607, by decide +kernel, EFL64Table.valid607⟩
private theorem row608 : TableAt 608 :=
  ⟨EFL64Table.anchors608, EFL64Table.rows608, by decide +kernel, EFL64Table.valid608⟩
private theorem row609 : TableAt 609 :=
  ⟨EFL64Table.anchors609, EFL64Table.rows609, by decide +kernel, EFL64Table.valid609⟩
private theorem row610 : TableAt 610 :=
  ⟨EFL64Table.anchors610, EFL64Table.rows610, by decide +kernel, EFL64Table.valid610⟩
private theorem row611 : TableAt 611 :=
  ⟨EFL64Table.anchors611, EFL64Table.rows611, by decide +kernel, EFL64Table.valid611⟩

theorem covered : CoversRange TableAt 600 612 := by
  refine fromOffset (Goal := TableAt) (lo := 600) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row600
  · exact row601
  · exact row602
  · exact row603
  · exact row604
  · exact row605
  · exact row606
  · exact row607
  · exact row608
  · exact row609
  · exact row610
  · exact row611

end EFL64Assembly.TableLink0600
