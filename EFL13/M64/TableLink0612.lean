module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0612_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0612
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row612 : TableAt 612 :=
  ⟨EFL64Table.anchors612, EFL64Table.rows612, by decide +kernel, EFL64Table.valid612⟩
private theorem row613 : TableAt 613 :=
  ⟨EFL64Table.anchors613, EFL64Table.rows613, by decide +kernel, EFL64Table.valid613⟩
private theorem row614 : TableAt 614 :=
  ⟨EFL64Table.anchors614, EFL64Table.rows614, by decide +kernel, EFL64Table.valid614⟩
private theorem row615 : TableAt 615 :=
  ⟨EFL64Table.anchors615, EFL64Table.rows615, by decide +kernel, EFL64Table.valid615⟩
private theorem row616 : TableAt 616 :=
  ⟨EFL64Table.anchors616, EFL64Table.rows616, by decide +kernel, EFL64Table.valid616⟩
private theorem row617 : TableAt 617 :=
  ⟨EFL64Table.anchors617, EFL64Table.rows617, by decide +kernel, EFL64Table.valid617⟩
private theorem row618 : TableAt 618 :=
  ⟨EFL64Table.anchors618, EFL64Table.rows618, by decide +kernel, EFL64Table.valid618⟩
private theorem row619 : TableAt 619 :=
  ⟨EFL64Table.anchors619, EFL64Table.rows619, by decide +kernel, EFL64Table.valid619⟩
private theorem row620 : TableAt 620 :=
  ⟨EFL64Table.anchors620, EFL64Table.rows620, by decide +kernel, EFL64Table.valid620⟩
private theorem row621 : TableAt 621 :=
  ⟨EFL64Table.anchors621, EFL64Table.rows621, by decide +kernel, EFL64Table.valid621⟩
private theorem row622 : TableAt 622 :=
  ⟨EFL64Table.anchors622, EFL64Table.rows622, by decide +kernel, EFL64Table.valid622⟩
private theorem row623 : TableAt 623 :=
  ⟨EFL64Table.anchors623, EFL64Table.rows623, by decide +kernel, EFL64Table.valid623⟩

theorem covered : CoversRange TableAt 612 624 := by
  refine fromOffset (Goal := TableAt) (lo := 612) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row612
  · exact row613
  · exact row614
  · exact row615
  · exact row616
  · exact row617
  · exact row618
  · exact row619
  · exact row620
  · exact row621
  · exact row622
  · exact row623

end EFL64Assembly.TableLink0612
