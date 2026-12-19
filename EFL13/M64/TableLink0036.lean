module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0036_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0036
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row36 : TableAt 36 :=
  ⟨EFL64Table.anchors36, EFL64Table.rows36, by decide +kernel, EFL64Table.valid36⟩
private theorem row37 : TableAt 37 :=
  ⟨EFL64Table.anchors37, EFL64Table.rows37, by decide +kernel, EFL64Table.valid37⟩
private theorem row38 : TableAt 38 :=
  ⟨EFL64Table.anchors38, EFL64Table.rows38, by decide +kernel, EFL64Table.valid38⟩
private theorem row39 : TableAt 39 :=
  ⟨EFL64Table.anchors39, EFL64Table.rows39, by decide +kernel, EFL64Table.valid39⟩
private theorem row40 : TableAt 40 :=
  ⟨EFL64Table.anchors40, EFL64Table.rows40, by decide +kernel, EFL64Table.valid40⟩
private theorem row41 : TableAt 41 :=
  ⟨EFL64Table.anchors41, EFL64Table.rows41, by decide +kernel, EFL64Table.valid41⟩
private theorem row42 : TableAt 42 :=
  ⟨EFL64Table.anchors42, EFL64Table.rows42, by decide +kernel, EFL64Table.valid42⟩
private theorem row43 : TableAt 43 :=
  ⟨EFL64Table.anchors43, EFL64Table.rows43, by decide +kernel, EFL64Table.valid43⟩
private theorem row44 : TableAt 44 :=
  ⟨EFL64Table.anchors44, EFL64Table.rows44, by decide +kernel, EFL64Table.valid44⟩
private theorem row45 : TableAt 45 :=
  ⟨EFL64Table.anchors45, EFL64Table.rows45, by decide +kernel, EFL64Table.valid45⟩
private theorem row46 : TableAt 46 :=
  ⟨EFL64Table.anchors46, EFL64Table.rows46, by decide +kernel, EFL64Table.valid46⟩
private theorem row47 : TableAt 47 :=
  ⟨EFL64Table.anchors47, EFL64Table.rows47, by decide +kernel, EFL64Table.valid47⟩

theorem covered : CoversRange TableAt 36 48 := by
  refine fromOffset (Goal := TableAt) (lo := 36) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47

end EFL64Assembly.TableLink0036
