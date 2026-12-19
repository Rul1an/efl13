module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0624_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0624
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row624 : TableAt 624 :=
  ⟨EFL64Table.anchors624, EFL64Table.rows624, by decide +kernel, EFL64Table.valid624⟩
private theorem row625 : TableAt 625 :=
  ⟨EFL64Table.anchors625, EFL64Table.rows625, by decide +kernel, EFL64Table.valid625⟩
private theorem row626 : TableAt 626 :=
  ⟨EFL64Table.anchors626, EFL64Table.rows626, by decide +kernel, EFL64Table.valid626⟩
private theorem row627 : TableAt 627 :=
  ⟨EFL64Table.anchors627, EFL64Table.rows627, by decide +kernel, EFL64Table.valid627⟩
private theorem row628 : TableAt 628 :=
  ⟨EFL64Table.anchors628, EFL64Table.rows628, by decide +kernel, EFL64Table.valid628⟩
private theorem row629 : TableAt 629 :=
  ⟨EFL64Table.anchors629, EFL64Table.rows629, by decide +kernel, EFL64Table.valid629⟩
private theorem row630 : TableAt 630 :=
  ⟨EFL64Table.anchors630, EFL64Table.rows630, by decide +kernel, EFL64Table.valid630⟩
private theorem row631 : TableAt 631 :=
  ⟨EFL64Table.anchors631, EFL64Table.rows631, by decide +kernel, EFL64Table.valid631⟩
private theorem row632 : TableAt 632 :=
  ⟨EFL64Table.anchors632, EFL64Table.rows632, by decide +kernel, EFL64Table.valid632⟩
private theorem row633 : TableAt 633 :=
  ⟨EFL64Table.anchors633, EFL64Table.rows633, by decide +kernel, EFL64Table.valid633⟩
private theorem row634 : TableAt 634 :=
  ⟨EFL64Table.anchors634, EFL64Table.rows634, by decide +kernel, EFL64Table.valid634⟩
private theorem row635 : TableAt 635 :=
  ⟨EFL64Table.anchors635, EFL64Table.rows635, by decide +kernel, EFL64Table.valid635⟩

theorem covered : CoversRange TableAt 624 636 := by
  refine fromOffset (Goal := TableAt) (lo := 624) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row624
  · exact row625
  · exact row626
  · exact row627
  · exact row628
  · exact row629
  · exact row630
  · exact row631
  · exact row632
  · exact row633
  · exact row634
  · exact row635

end EFL64Assembly.TableLink0624
