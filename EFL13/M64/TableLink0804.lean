module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0804_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0804
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row804 : TableAt 804 :=
  ⟨EFL64Table.anchors804, EFL64Table.rows804, by decide +kernel, EFL64Table.valid804⟩
private theorem row805 : TableAt 805 :=
  ⟨EFL64Table.anchors805, EFL64Table.rows805, by decide +kernel, EFL64Table.valid805⟩
private theorem row806 : TableAt 806 :=
  ⟨EFL64Table.anchors806, EFL64Table.rows806, by decide +kernel, EFL64Table.valid806⟩
private theorem row807 : TableAt 807 :=
  ⟨EFL64Table.anchors807, EFL64Table.rows807, by decide +kernel, EFL64Table.valid807⟩
private theorem row808 : TableAt 808 :=
  ⟨EFL64Table.anchors808, EFL64Table.rows808, by decide +kernel, EFL64Table.valid808⟩
private theorem row809 : TableAt 809 :=
  ⟨EFL64Table.anchors809, EFL64Table.rows809, by decide +kernel, EFL64Table.valid809⟩
private theorem row810 : TableAt 810 :=
  ⟨EFL64Table.anchors810, EFL64Table.rows810, by decide +kernel, EFL64Table.valid810⟩
private theorem row811 : TableAt 811 :=
  ⟨EFL64Table.anchors811, EFL64Table.rows811, by decide +kernel, EFL64Table.valid811⟩
private theorem row812 : TableAt 812 :=
  ⟨EFL64Table.anchors812, EFL64Table.rows812, by decide +kernel, EFL64Table.valid812⟩
private theorem row813 : TableAt 813 :=
  ⟨EFL64Table.anchors813, EFL64Table.rows813, by decide +kernel, EFL64Table.valid813⟩
private theorem row814 : TableAt 814 :=
  ⟨EFL64Table.anchors814, EFL64Table.rows814, by decide +kernel, EFL64Table.valid814⟩
private theorem row815 : TableAt 815 :=
  ⟨EFL64Table.anchors815, EFL64Table.rows815, by decide +kernel, EFL64Table.valid815⟩

theorem covered : CoversRange TableAt 804 816 := by
  refine fromOffset (Goal := TableAt) (lo := 804) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row804
  · exact row805
  · exact row806
  · exact row807
  · exact row808
  · exact row809
  · exact row810
  · exact row811
  · exact row812
  · exact row813
  · exact row814
  · exact row815

end EFL64Assembly.TableLink0804
