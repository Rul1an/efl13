module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0012_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0012
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row12 : TableAt 12 :=
  ⟨EFL64Table.anchors12, EFL64Table.rows12, by decide +kernel, EFL64Table.valid12⟩
private theorem row13 : TableAt 13 :=
  ⟨EFL64Table.anchors13, EFL64Table.rows13, by decide +kernel, EFL64Table.valid13⟩
private theorem row14 : TableAt 14 :=
  ⟨EFL64Table.anchors14, EFL64Table.rows14, by decide +kernel, EFL64Table.valid14⟩
private theorem row15 : TableAt 15 :=
  ⟨EFL64Table.anchors15, EFL64Table.rows15, by decide +kernel, EFL64Table.valid15⟩
private theorem row16 : TableAt 16 :=
  ⟨EFL64Table.anchors16, EFL64Table.rows16, by decide +kernel, EFL64Table.valid16⟩
private theorem row17 : TableAt 17 :=
  ⟨EFL64Table.anchors17, EFL64Table.rows17, by decide +kernel, EFL64Table.valid17⟩
private theorem row18 : TableAt 18 :=
  ⟨EFL64Table.anchors18, EFL64Table.rows18, by decide +kernel, EFL64Table.valid18⟩
private theorem row19 : TableAt 19 :=
  ⟨EFL64Table.anchors19, EFL64Table.rows19, by decide +kernel, EFL64Table.valid19⟩
private theorem row20 : TableAt 20 :=
  ⟨EFL64Table.anchors20, EFL64Table.rows20, by decide +kernel, EFL64Table.valid20⟩
private theorem row21 : TableAt 21 :=
  ⟨EFL64Table.anchors21, EFL64Table.rows21, by decide +kernel, EFL64Table.valid21⟩
private theorem row22 : TableAt 22 :=
  ⟨EFL64Table.anchors22, EFL64Table.rows22, by decide +kernel, EFL64Table.valid22⟩
private theorem row23 : TableAt 23 :=
  ⟨EFL64Table.anchors23, EFL64Table.rows23, by decide +kernel, EFL64Table.valid23⟩

theorem covered : CoversRange TableAt 12 24 := by
  refine fromOffset (Goal := TableAt) (lo := 12) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23

end EFL64Assembly.TableLink0012
