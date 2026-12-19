module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0780_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0780
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row780 : TableAt 780 :=
  ⟨EFL64Table.anchors780, EFL64Table.rows780, by decide +kernel, EFL64Table.valid780⟩
private theorem row781 : TableAt 781 :=
  ⟨EFL64Table.anchors781, EFL64Table.rows781, by decide +kernel, EFL64Table.valid781⟩
private theorem row782 : TableAt 782 :=
  ⟨EFL64Table.anchors782, EFL64Table.rows782, by decide +kernel, EFL64Table.valid782⟩
private theorem row783 : TableAt 783 :=
  ⟨EFL64Table.anchors783, EFL64Table.rows783, by decide +kernel, EFL64Table.valid783⟩
private theorem row784 : TableAt 784 :=
  ⟨EFL64Table.anchors784, EFL64Table.rows784, by decide +kernel, EFL64Table.valid784⟩
private theorem row785 : TableAt 785 :=
  ⟨EFL64Table.anchors785, EFL64Table.rows785, by decide +kernel, EFL64Table.valid785⟩
private theorem row786 : TableAt 786 :=
  ⟨EFL64Table.anchors786, EFL64Table.rows786, by decide +kernel, EFL64Table.valid786⟩
private theorem row787 : TableAt 787 :=
  ⟨EFL64Table.anchors787, EFL64Table.rows787, by decide +kernel, EFL64Table.valid787⟩
private theorem row788 : TableAt 788 :=
  ⟨EFL64Table.anchors788, EFL64Table.rows788, by decide +kernel, EFL64Table.valid788⟩
private theorem row789 : TableAt 789 :=
  ⟨EFL64Table.anchors789, EFL64Table.rows789, by decide +kernel, EFL64Table.valid789⟩
private theorem row790 : TableAt 790 :=
  ⟨EFL64Table.anchors790, EFL64Table.rows790, by decide +kernel, EFL64Table.valid790⟩
private theorem row791 : TableAt 791 :=
  ⟨EFL64Table.anchors791, EFL64Table.rows791, by decide +kernel, EFL64Table.valid791⟩

theorem covered : CoversRange TableAt 780 792 := by
  refine fromOffset (Goal := TableAt) (lo := 780) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row780
  · exact row781
  · exact row782
  · exact row783
  · exact row784
  · exact row785
  · exact row786
  · exact row787
  · exact row788
  · exact row789
  · exact row790
  · exact row791

end EFL64Assembly.TableLink0780
