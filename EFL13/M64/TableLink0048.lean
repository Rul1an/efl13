module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0048_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0048
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row48 : TableAt 48 :=
  ⟨EFL64Table.anchors48, EFL64Table.rows48, by decide +kernel, EFL64Table.valid48⟩
private theorem row49 : TableAt 49 :=
  ⟨EFL64Table.anchors49, EFL64Table.rows49, by decide +kernel, EFL64Table.valid49⟩
private theorem row50 : TableAt 50 :=
  ⟨EFL64Table.anchors50, EFL64Table.rows50, by decide +kernel, EFL64Table.valid50⟩
private theorem row51 : TableAt 51 :=
  ⟨EFL64Table.anchors51, EFL64Table.rows51, by decide +kernel, EFL64Table.valid51⟩
private theorem row52 : TableAt 52 :=
  ⟨EFL64Table.anchors52, EFL64Table.rows52, by decide +kernel, EFL64Table.valid52⟩
private theorem row53 : TableAt 53 :=
  ⟨EFL64Table.anchors53, EFL64Table.rows53, by decide +kernel, EFL64Table.valid53⟩
private theorem row54 : TableAt 54 :=
  ⟨EFL64Table.anchors54, EFL64Table.rows54, by decide +kernel, EFL64Table.valid54⟩
private theorem row55 : TableAt 55 :=
  ⟨EFL64Table.anchors55, EFL64Table.rows55, by decide +kernel, EFL64Table.valid55⟩
private theorem row56 : TableAt 56 :=
  ⟨EFL64Table.anchors56, EFL64Table.rows56, by decide +kernel, EFL64Table.valid56⟩
private theorem row57 : TableAt 57 :=
  ⟨EFL64Table.anchors57, EFL64Table.rows57, by decide +kernel, EFL64Table.valid57⟩
private theorem row58 : TableAt 58 :=
  ⟨EFL64Table.anchors58, EFL64Table.rows58, by decide +kernel, EFL64Table.valid58⟩
private theorem row59 : TableAt 59 :=
  ⟨EFL64Table.anchors59, EFL64Table.rows59, by decide +kernel, EFL64Table.valid59⟩

theorem covered : CoversRange TableAt 48 60 := by
  refine fromOffset (Goal := TableAt) (lo := 48) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59

end EFL64Assembly.TableLink0048
