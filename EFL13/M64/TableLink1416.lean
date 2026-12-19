module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1416_3
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1416
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1416 : TableAt 1416 :=
  ⟨EFL64Table.anchors1416, EFL64Table.rows1416, by decide +kernel, EFL64Table.valid1416⟩
private theorem row1417 : TableAt 1417 :=
  ⟨EFL64Table.anchors1417, EFL64Table.rows1417, by decide +kernel, EFL64Table.valid1417⟩
private theorem row1418 : TableAt 1418 :=
  ⟨EFL64Table.anchors1418, EFL64Table.rows1418, by decide +kernel, EFL64Table.valid1418⟩

theorem covered : CoversRange TableAt 1416 1419 := by
  refine fromOffset (Goal := TableAt) (lo := 1416) (width := 3) (by decide) ?_
  intro j
  fin_cases j
  · exact row1416
  · exact row1417
  · exact row1418

end EFL64Assembly.TableLink1416
