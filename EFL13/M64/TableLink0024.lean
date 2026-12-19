module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0024_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0024
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row24 : TableAt 24 :=
  ⟨EFL64Table.anchors24, EFL64Table.rows24, by decide +kernel, EFL64Table.valid24⟩
private theorem row25 : TableAt 25 :=
  ⟨EFL64Table.anchors25, EFL64Table.rows25, by decide +kernel, EFL64Table.valid25⟩
private theorem row26 : TableAt 26 :=
  ⟨EFL64Table.anchors26, EFL64Table.rows26, by decide +kernel, EFL64Table.valid26⟩
private theorem row27 : TableAt 27 :=
  ⟨EFL64Table.anchors27, EFL64Table.rows27, by decide +kernel, EFL64Table.valid27⟩
private theorem row28 : TableAt 28 :=
  ⟨EFL64Table.anchors28, EFL64Table.rows28, by decide +kernel, EFL64Table.valid28⟩
private theorem row29 : TableAt 29 :=
  ⟨EFL64Table.anchors29, EFL64Table.rows29, by decide +kernel, EFL64Table.valid29⟩
private theorem row30 : TableAt 30 :=
  ⟨EFL64Table.anchors30, EFL64Table.rows30, by decide +kernel, EFL64Table.valid30⟩
private theorem row31 : TableAt 31 :=
  ⟨EFL64Table.anchors31, EFL64Table.rows31, by decide +kernel, EFL64Table.valid31⟩
private theorem row32 : TableAt 32 :=
  ⟨EFL64Table.anchors32, EFL64Table.rows32, by decide +kernel, EFL64Table.valid32⟩
private theorem row33 : TableAt 33 :=
  ⟨EFL64Table.anchors33, EFL64Table.rows33, by decide +kernel, EFL64Table.valid33⟩
private theorem row34 : TableAt 34 :=
  ⟨EFL64Table.anchors34, EFL64Table.rows34, by decide +kernel, EFL64Table.valid34⟩
private theorem row35 : TableAt 35 :=
  ⟨EFL64Table.anchors35, EFL64Table.rows35, by decide +kernel, EFL64Table.valid35⟩

theorem covered : CoversRange TableAt 24 36 := by
  refine fromOffset (Goal := TableAt) (lo := 24) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35

end EFL64Assembly.TableLink0024
