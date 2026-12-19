module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0504_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0504
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row504 : TableAt 504 :=
  ⟨EFL64Table.anchors504, EFL64Table.rows504, by decide +kernel, EFL64Table.valid504⟩
private theorem row505 : TableAt 505 :=
  ⟨EFL64Table.anchors505, EFL64Table.rows505, by decide +kernel, EFL64Table.valid505⟩
private theorem row506 : TableAt 506 :=
  ⟨EFL64Table.anchors506, EFL64Table.rows506, by decide +kernel, EFL64Table.valid506⟩
private theorem row507 : TableAt 507 :=
  ⟨EFL64Table.anchors507, EFL64Table.rows507, by decide +kernel, EFL64Table.valid507⟩
private theorem row508 : TableAt 508 :=
  ⟨EFL64Table.anchors508, EFL64Table.rows508, by decide +kernel, EFL64Table.valid508⟩
private theorem row509 : TableAt 509 :=
  ⟨EFL64Table.anchors509, EFL64Table.rows509, by decide +kernel, EFL64Table.valid509⟩
private theorem row510 : TableAt 510 :=
  ⟨EFL64Table.anchors510, EFL64Table.rows510, by decide +kernel, EFL64Table.valid510⟩
private theorem row511 : TableAt 511 :=
  ⟨EFL64Table.anchors511, EFL64Table.rows511, by decide +kernel, EFL64Table.valid511⟩
private theorem row512 : TableAt 512 :=
  ⟨EFL64Table.anchors512, EFL64Table.rows512, by decide +kernel, EFL64Table.valid512⟩
private theorem row513 : TableAt 513 :=
  ⟨EFL64Table.anchors513, EFL64Table.rows513, by decide +kernel, EFL64Table.valid513⟩
private theorem row514 : TableAt 514 :=
  ⟨EFL64Table.anchors514, EFL64Table.rows514, by decide +kernel, EFL64Table.valid514⟩
private theorem row515 : TableAt 515 :=
  ⟨EFL64Table.anchors515, EFL64Table.rows515, by decide +kernel, EFL64Table.valid515⟩

theorem covered : CoversRange TableAt 504 516 := by
  refine fromOffset (Goal := TableAt) (lo := 504) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row504
  · exact row505
  · exact row506
  · exact row507
  · exact row508
  · exact row509
  · exact row510
  · exact row511
  · exact row512
  · exact row513
  · exact row514
  · exact row515

end EFL64Assembly.TableLink0504
