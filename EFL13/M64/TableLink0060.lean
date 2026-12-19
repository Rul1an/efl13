module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0060_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0060
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row60 : TableAt 60 :=
  ⟨EFL64Table.anchors60, EFL64Table.rows60, by decide +kernel, EFL64Table.valid60⟩
private theorem row61 : TableAt 61 :=
  ⟨EFL64Table.anchors61, EFL64Table.rows61, by decide +kernel, EFL64Table.valid61⟩
private theorem row62 : TableAt 62 :=
  ⟨EFL64Table.anchors62, EFL64Table.rows62, by decide +kernel, EFL64Table.valid62⟩
private theorem row63 : TableAt 63 :=
  ⟨EFL64Table.anchors63, EFL64Table.rows63, by decide +kernel, EFL64Table.valid63⟩
private theorem row64 : TableAt 64 :=
  ⟨EFL64Table.anchors64, EFL64Table.rows64, by decide +kernel, EFL64Table.valid64⟩
private theorem row65 : TableAt 65 :=
  ⟨EFL64Table.anchors65, EFL64Table.rows65, by decide +kernel, EFL64Table.valid65⟩
private theorem row66 : TableAt 66 :=
  ⟨EFL64Table.anchors66, EFL64Table.rows66, by decide +kernel, EFL64Table.valid66⟩
private theorem row67 : TableAt 67 :=
  ⟨EFL64Table.anchors67, EFL64Table.rows67, by decide +kernel, EFL64Table.valid67⟩
private theorem row68 : TableAt 68 :=
  ⟨EFL64Table.anchors68, EFL64Table.rows68, by decide +kernel, EFL64Table.valid68⟩
private theorem row69 : TableAt 69 :=
  ⟨EFL64Table.anchors69, EFL64Table.rows69, by decide +kernel, EFL64Table.valid69⟩
private theorem row70 : TableAt 70 :=
  ⟨EFL64Table.anchors70, EFL64Table.rows70, by decide +kernel, EFL64Table.valid70⟩
private theorem row71 : TableAt 71 :=
  ⟨EFL64Table.anchors71, EFL64Table.rows71, by decide +kernel, EFL64Table.valid71⟩

theorem covered : CoversRange TableAt 60 72 := by
  refine fromOffset (Goal := TableAt) (lo := 60) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71

end EFL64Assembly.TableLink0060
