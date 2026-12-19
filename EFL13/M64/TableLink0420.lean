module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0420_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0420
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row420 : TableAt 420 :=
  ⟨EFL64Table.anchors420, EFL64Table.rows420, by decide +kernel, EFL64Table.valid420⟩
private theorem row421 : TableAt 421 :=
  ⟨EFL64Table.anchors421, EFL64Table.rows421, by decide +kernel, EFL64Table.valid421⟩
private theorem row422 : TableAt 422 :=
  ⟨EFL64Table.anchors422, EFL64Table.rows422, by decide +kernel, EFL64Table.valid422⟩
private theorem row423 : TableAt 423 :=
  ⟨EFL64Table.anchors423, EFL64Table.rows423, by decide +kernel, EFL64Table.valid423⟩
private theorem row424 : TableAt 424 :=
  ⟨EFL64Table.anchors424, EFL64Table.rows424, by decide +kernel, EFL64Table.valid424⟩
private theorem row425 : TableAt 425 :=
  ⟨EFL64Table.anchors425, EFL64Table.rows425, by decide +kernel, EFL64Table.valid425⟩
private theorem row426 : TableAt 426 :=
  ⟨EFL64Table.anchors426, EFL64Table.rows426, by decide +kernel, EFL64Table.valid426⟩
private theorem row427 : TableAt 427 :=
  ⟨EFL64Table.anchors427, EFL64Table.rows427, by decide +kernel, EFL64Table.valid427⟩
private theorem row428 : TableAt 428 :=
  ⟨EFL64Table.anchors428, EFL64Table.rows428, by decide +kernel, EFL64Table.valid428⟩
private theorem row429 : TableAt 429 :=
  ⟨EFL64Table.anchors429, EFL64Table.rows429, by decide +kernel, EFL64Table.valid429⟩
private theorem row430 : TableAt 430 :=
  ⟨EFL64Table.anchors430, EFL64Table.rows430, by decide +kernel, EFL64Table.valid430⟩
private theorem row431 : TableAt 431 :=
  ⟨EFL64Table.anchors431, EFL64Table.rows431, by decide +kernel, EFL64Table.valid431⟩

theorem covered : CoversRange TableAt 420 432 := by
  refine fromOffset (Goal := TableAt) (lo := 420) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row420
  · exact row421
  · exact row422
  · exact row423
  · exact row424
  · exact row425
  · exact row426
  · exact row427
  · exact row428
  · exact row429
  · exact row430
  · exact row431

end EFL64Assembly.TableLink0420
