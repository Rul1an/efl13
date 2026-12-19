module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0648_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0648
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row648 : TableAt 648 :=
  ⟨EFL64Table.anchors648, EFL64Table.rows648, by decide +kernel, EFL64Table.valid648⟩
private theorem row649 : TableAt 649 :=
  ⟨EFL64Table.anchors649, EFL64Table.rows649, by decide +kernel, EFL64Table.valid649⟩
private theorem row650 : TableAt 650 :=
  ⟨EFL64Table.anchors650, EFL64Table.rows650, by decide +kernel, EFL64Table.valid650⟩
private theorem row651 : TableAt 651 :=
  ⟨EFL64Table.anchors651, EFL64Table.rows651, by decide +kernel, EFL64Table.valid651⟩
private theorem row652 : TableAt 652 :=
  ⟨EFL64Table.anchors652, EFL64Table.rows652, by decide +kernel, EFL64Table.valid652⟩
private theorem row653 : TableAt 653 :=
  ⟨EFL64Table.anchors653, EFL64Table.rows653, by decide +kernel, EFL64Table.valid653⟩
private theorem row654 : TableAt 654 :=
  ⟨EFL64Table.anchors654, EFL64Table.rows654, by decide +kernel, EFL64Table.valid654⟩
private theorem row655 : TableAt 655 :=
  ⟨EFL64Table.anchors655, EFL64Table.rows655, by decide +kernel, EFL64Table.valid655⟩
private theorem row656 : TableAt 656 :=
  ⟨EFL64Table.anchors656, EFL64Table.rows656, by decide +kernel, EFL64Table.valid656⟩
private theorem row657 : TableAt 657 :=
  ⟨EFL64Table.anchors657, EFL64Table.rows657, by decide +kernel, EFL64Table.valid657⟩
private theorem row658 : TableAt 658 :=
  ⟨EFL64Table.anchors658, EFL64Table.rows658, by decide +kernel, EFL64Table.valid658⟩
private theorem row659 : TableAt 659 :=
  ⟨EFL64Table.anchors659, EFL64Table.rows659, by decide +kernel, EFL64Table.valid659⟩

theorem covered : CoversRange TableAt 648 660 := by
  refine fromOffset (Goal := TableAt) (lo := 648) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row648
  · exact row649
  · exact row650
  · exact row651
  · exact row652
  · exact row653
  · exact row654
  · exact row655
  · exact row656
  · exact row657
  · exact row658
  · exact row659

end EFL64Assembly.TableLink0648
