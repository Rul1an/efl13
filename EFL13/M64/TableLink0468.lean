module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0468_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0468
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row468 : TableAt 468 :=
  ⟨EFL64Table.anchors468, EFL64Table.rows468, by decide +kernel, EFL64Table.valid468⟩
private theorem row469 : TableAt 469 :=
  ⟨EFL64Table.anchors469, EFL64Table.rows469, by decide +kernel, EFL64Table.valid469⟩
private theorem row470 : TableAt 470 :=
  ⟨EFL64Table.anchors470, EFL64Table.rows470, by decide +kernel, EFL64Table.valid470⟩
private theorem row471 : TableAt 471 :=
  ⟨EFL64Table.anchors471, EFL64Table.rows471, by decide +kernel, EFL64Table.valid471⟩
private theorem row472 : TableAt 472 :=
  ⟨EFL64Table.anchors472, EFL64Table.rows472, by decide +kernel, EFL64Table.valid472⟩
private theorem row473 : TableAt 473 :=
  ⟨EFL64Table.anchors473, EFL64Table.rows473, by decide +kernel, EFL64Table.valid473⟩
private theorem row474 : TableAt 474 :=
  ⟨EFL64Table.anchors474, EFL64Table.rows474, by decide +kernel, EFL64Table.valid474⟩
private theorem row475 : TableAt 475 :=
  ⟨EFL64Table.anchors475, EFL64Table.rows475, by decide +kernel, EFL64Table.valid475⟩
private theorem row476 : TableAt 476 :=
  ⟨EFL64Table.anchors476, EFL64Table.rows476, by decide +kernel, EFL64Table.valid476⟩
private theorem row477 : TableAt 477 :=
  ⟨EFL64Table.anchors477, EFL64Table.rows477, by decide +kernel, EFL64Table.valid477⟩
private theorem row478 : TableAt 478 :=
  ⟨EFL64Table.anchors478, EFL64Table.rows478, by decide +kernel, EFL64Table.valid478⟩
private theorem row479 : TableAt 479 :=
  ⟨EFL64Table.anchors479, EFL64Table.rows479, by decide +kernel, EFL64Table.valid479⟩

theorem covered : CoversRange TableAt 468 480 := by
  refine fromOffset (Goal := TableAt) (lo := 468) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row468
  · exact row469
  · exact row470
  · exact row471
  · exact row472
  · exact row473
  · exact row474
  · exact row475
  · exact row476
  · exact row477
  · exact row478
  · exact row479

end EFL64Assembly.TableLink0468
