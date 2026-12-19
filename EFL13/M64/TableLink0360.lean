module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0360_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0360
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row360 : TableAt 360 :=
  ⟨EFL64Table.anchors360, EFL64Table.rows360, by decide +kernel, EFL64Table.valid360⟩
private theorem row361 : TableAt 361 :=
  ⟨EFL64Table.anchors361, EFL64Table.rows361, by decide +kernel, EFL64Table.valid361⟩
private theorem row362 : TableAt 362 :=
  ⟨EFL64Table.anchors362, EFL64Table.rows362, by decide +kernel, EFL64Table.valid362⟩
private theorem row363 : TableAt 363 :=
  ⟨EFL64Table.anchors363, EFL64Table.rows363, by decide +kernel, EFL64Table.valid363⟩
private theorem row364 : TableAt 364 :=
  ⟨EFL64Table.anchors364, EFL64Table.rows364, by decide +kernel, EFL64Table.valid364⟩
private theorem row365 : TableAt 365 :=
  ⟨EFL64Table.anchors365, EFL64Table.rows365, by decide +kernel, EFL64Table.valid365⟩
private theorem row366 : TableAt 366 :=
  ⟨EFL64Table.anchors366, EFL64Table.rows366, by decide +kernel, EFL64Table.valid366⟩
private theorem row367 : TableAt 367 :=
  ⟨EFL64Table.anchors367, EFL64Table.rows367, by decide +kernel, EFL64Table.valid367⟩
private theorem row368 : TableAt 368 :=
  ⟨EFL64Table.anchors368, EFL64Table.rows368, by decide +kernel, EFL64Table.valid368⟩
private theorem row369 : TableAt 369 :=
  ⟨EFL64Table.anchors369, EFL64Table.rows369, by decide +kernel, EFL64Table.valid369⟩
private theorem row370 : TableAt 370 :=
  ⟨EFL64Table.anchors370, EFL64Table.rows370, by decide +kernel, EFL64Table.valid370⟩
private theorem row371 : TableAt 371 :=
  ⟨EFL64Table.anchors371, EFL64Table.rows371, by decide +kernel, EFL64Table.valid371⟩

theorem covered : CoversRange TableAt 360 372 := by
  refine fromOffset (Goal := TableAt) (lo := 360) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row360
  · exact row361
  · exact row362
  · exact row363
  · exact row364
  · exact row365
  · exact row366
  · exact row367
  · exact row368
  · exact row369
  · exact row370
  · exact row371

end EFL64Assembly.TableLink0360
