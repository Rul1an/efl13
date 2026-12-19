module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0072_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0072
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row72 : TableAt 72 :=
  ⟨EFL64Table.anchors72, EFL64Table.rows72, by decide +kernel, EFL64Table.valid72⟩
private theorem row73 : TableAt 73 :=
  ⟨EFL64Table.anchors73, EFL64Table.rows73, by decide +kernel, EFL64Table.valid73⟩
private theorem row74 : TableAt 74 :=
  ⟨EFL64Table.anchors74, EFL64Table.rows74, by decide +kernel, EFL64Table.valid74⟩
private theorem row75 : TableAt 75 :=
  ⟨EFL64Table.anchors75, EFL64Table.rows75, by decide +kernel, EFL64Table.valid75⟩
private theorem row76 : TableAt 76 :=
  ⟨EFL64Table.anchors76, EFL64Table.rows76, by decide +kernel, EFL64Table.valid76⟩
private theorem row77 : TableAt 77 :=
  ⟨EFL64Table.anchors77, EFL64Table.rows77, by decide +kernel, EFL64Table.valid77⟩
private theorem row78 : TableAt 78 :=
  ⟨EFL64Table.anchors78, EFL64Table.rows78, by decide +kernel, EFL64Table.valid78⟩
private theorem row79 : TableAt 79 :=
  ⟨EFL64Table.anchors79, EFL64Table.rows79, by decide +kernel, EFL64Table.valid79⟩
private theorem row80 : TableAt 80 :=
  ⟨EFL64Table.anchors80, EFL64Table.rows80, by decide +kernel, EFL64Table.valid80⟩
private theorem row81 : TableAt 81 :=
  ⟨EFL64Table.anchors81, EFL64Table.rows81, by decide +kernel, EFL64Table.valid81⟩
private theorem row82 : TableAt 82 :=
  ⟨EFL64Table.anchors82, EFL64Table.rows82, by decide +kernel, EFL64Table.valid82⟩
private theorem row83 : TableAt 83 :=
  ⟨EFL64Table.anchors83, EFL64Table.rows83, by decide +kernel, EFL64Table.valid83⟩

theorem covered : CoversRange TableAt 72 84 := by
  refine fromOffset (Goal := TableAt) (lo := 72) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83

end EFL64Assembly.TableLink0072
