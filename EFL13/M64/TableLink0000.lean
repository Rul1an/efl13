module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0000_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0000
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row0 : TableAt 0 :=
  ⟨EFL64Table.anchors0, EFL64Table.rows0, by decide +kernel, EFL64Table.valid0⟩
private theorem row1 : TableAt 1 :=
  ⟨EFL64Table.anchors1, EFL64Table.rows1, by decide +kernel, EFL64Table.valid1⟩
private theorem row2 : TableAt 2 :=
  ⟨EFL64Table.anchors2, EFL64Table.rows2, by decide +kernel, EFL64Table.valid2⟩
private theorem row3 : TableAt 3 :=
  ⟨EFL64Table.anchors3, EFL64Table.rows3, by decide +kernel, EFL64Table.valid3⟩
private theorem row4 : TableAt 4 :=
  ⟨EFL64Table.anchors4, EFL64Table.rows4, by decide +kernel, EFL64Table.valid4⟩
private theorem row5 : TableAt 5 :=
  ⟨EFL64Table.anchors5, EFL64Table.rows5, by decide +kernel, EFL64Table.valid5⟩
private theorem row6 : TableAt 6 :=
  ⟨EFL64Table.anchors6, EFL64Table.rows6, by decide +kernel, EFL64Table.valid6⟩
private theorem row7 : TableAt 7 :=
  ⟨EFL64Table.anchors7, EFL64Table.rows7, by decide +kernel, EFL64Table.valid7⟩
private theorem row8 : TableAt 8 :=
  ⟨EFL64Table.anchors8, EFL64Table.rows8, by decide +kernel, EFL64Table.valid8⟩
private theorem row9 : TableAt 9 :=
  ⟨EFL64Table.anchors9, EFL64Table.rows9, by decide +kernel, EFL64Table.valid9⟩
private theorem row10 : TableAt 10 :=
  ⟨EFL64Table.anchors10, EFL64Table.rows10, by decide +kernel, EFL64Table.valid10⟩
private theorem row11 : TableAt 11 :=
  ⟨EFL64Table.anchors11, EFL64Table.rows11, by decide +kernel, EFL64Table.valid11⟩

theorem covered : CoversRange TableAt 0 12 := by
  refine fromOffset (Goal := TableAt) (lo := 0) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11

end EFL64Assembly.TableLink0000
