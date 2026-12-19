module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0696_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0696
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row696 : TableAt 696 :=
  ⟨EFL64Table.anchors696, EFL64Table.rows696, by decide +kernel, EFL64Table.valid696⟩
private theorem row697 : TableAt 697 :=
  ⟨EFL64Table.anchors697, EFL64Table.rows697, by decide +kernel, EFL64Table.valid697⟩
private theorem row698 : TableAt 698 :=
  ⟨EFL64Table.anchors698, EFL64Table.rows698, by decide +kernel, EFL64Table.valid698⟩
private theorem row699 : TableAt 699 :=
  ⟨EFL64Table.anchors699, EFL64Table.rows699, by decide +kernel, EFL64Table.valid699⟩
private theorem row700 : TableAt 700 :=
  ⟨EFL64Table.anchors700, EFL64Table.rows700, by decide +kernel, EFL64Table.valid700⟩
private theorem row701 : TableAt 701 :=
  ⟨EFL64Table.anchors701, EFL64Table.rows701, by decide +kernel, EFL64Table.valid701⟩
private theorem row702 : TableAt 702 :=
  ⟨EFL64Table.anchors702, EFL64Table.rows702, by decide +kernel, EFL64Table.valid702⟩
private theorem row703 : TableAt 703 :=
  ⟨EFL64Table.anchors703, EFL64Table.rows703, by decide +kernel, EFL64Table.valid703⟩
private theorem row704 : TableAt 704 :=
  ⟨EFL64Table.anchors704, EFL64Table.rows704, by decide +kernel, EFL64Table.valid704⟩
private theorem row705 : TableAt 705 :=
  ⟨EFL64Table.anchors705, EFL64Table.rows705, by decide +kernel, EFL64Table.valid705⟩
private theorem row706 : TableAt 706 :=
  ⟨EFL64Table.anchors706, EFL64Table.rows706, by decide +kernel, EFL64Table.valid706⟩
private theorem row707 : TableAt 707 :=
  ⟨EFL64Table.anchors707, EFL64Table.rows707, by decide +kernel, EFL64Table.valid707⟩

theorem covered : CoversRange TableAt 696 708 := by
  refine fromOffset (Goal := TableAt) (lo := 696) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row696
  · exact row697
  · exact row698
  · exact row699
  · exact row700
  · exact row701
  · exact row702
  · exact row703
  · exact row704
  · exact row705
  · exact row706
  · exact row707

end EFL64Assembly.TableLink0696
