module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0432_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0432
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row432 : TableAt 432 :=
  ⟨EFL64Table.anchors432, EFL64Table.rows432, by decide +kernel, EFL64Table.valid432⟩
private theorem row433 : TableAt 433 :=
  ⟨EFL64Table.anchors433, EFL64Table.rows433, by decide +kernel, EFL64Table.valid433⟩
private theorem row434 : TableAt 434 :=
  ⟨EFL64Table.anchors434, EFL64Table.rows434, by decide +kernel, EFL64Table.valid434⟩
private theorem row435 : TableAt 435 :=
  ⟨EFL64Table.anchors435, EFL64Table.rows435, by decide +kernel, EFL64Table.valid435⟩
private theorem row436 : TableAt 436 :=
  ⟨EFL64Table.anchors436, EFL64Table.rows436, by decide +kernel, EFL64Table.valid436⟩
private theorem row437 : TableAt 437 :=
  ⟨EFL64Table.anchors437, EFL64Table.rows437, by decide +kernel, EFL64Table.valid437⟩
private theorem row438 : TableAt 438 :=
  ⟨EFL64Table.anchors438, EFL64Table.rows438, by decide +kernel, EFL64Table.valid438⟩
private theorem row439 : TableAt 439 :=
  ⟨EFL64Table.anchors439, EFL64Table.rows439, by decide +kernel, EFL64Table.valid439⟩
private theorem row440 : TableAt 440 :=
  ⟨EFL64Table.anchors440, EFL64Table.rows440, by decide +kernel, EFL64Table.valid440⟩
private theorem row441 : TableAt 441 :=
  ⟨EFL64Table.anchors441, EFL64Table.rows441, by decide +kernel, EFL64Table.valid441⟩
private theorem row442 : TableAt 442 :=
  ⟨EFL64Table.anchors442, EFL64Table.rows442, by decide +kernel, EFL64Table.valid442⟩
private theorem row443 : TableAt 443 :=
  ⟨EFL64Table.anchors443, EFL64Table.rows443, by decide +kernel, EFL64Table.valid443⟩

theorem covered : CoversRange TableAt 432 444 := by
  refine fromOffset (Goal := TableAt) (lo := 432) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row432
  · exact row433
  · exact row434
  · exact row435
  · exact row436
  · exact row437
  · exact row438
  · exact row439
  · exact row440
  · exact row441
  · exact row442
  · exact row443

end EFL64Assembly.TableLink0432
