module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0768_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0768
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row768 : TableAt 768 :=
  ⟨EFL64Table.anchors768, EFL64Table.rows768, by decide +kernel, EFL64Table.valid768⟩
private theorem row769 : TableAt 769 :=
  ⟨EFL64Table.anchors769, EFL64Table.rows769, by decide +kernel, EFL64Table.valid769⟩
private theorem row770 : TableAt 770 :=
  ⟨EFL64Table.anchors770, EFL64Table.rows770, by decide +kernel, EFL64Table.valid770⟩
private theorem row771 : TableAt 771 :=
  ⟨EFL64Table.anchors771, EFL64Table.rows771, by decide +kernel, EFL64Table.valid771⟩
private theorem row772 : TableAt 772 :=
  ⟨EFL64Table.anchors772, EFL64Table.rows772, by decide +kernel, EFL64Table.valid772⟩
private theorem row773 : TableAt 773 :=
  ⟨EFL64Table.anchors773, EFL64Table.rows773, by decide +kernel, EFL64Table.valid773⟩
private theorem row774 : TableAt 774 :=
  ⟨EFL64Table.anchors774, EFL64Table.rows774, by decide +kernel, EFL64Table.valid774⟩
private theorem row775 : TableAt 775 :=
  ⟨EFL64Table.anchors775, EFL64Table.rows775, by decide +kernel, EFL64Table.valid775⟩
private theorem row776 : TableAt 776 :=
  ⟨EFL64Table.anchors776, EFL64Table.rows776, by decide +kernel, EFL64Table.valid776⟩
private theorem row777 : TableAt 777 :=
  ⟨EFL64Table.anchors777, EFL64Table.rows777, by decide +kernel, EFL64Table.valid777⟩
private theorem row778 : TableAt 778 :=
  ⟨EFL64Table.anchors778, EFL64Table.rows778, by decide +kernel, EFL64Table.valid778⟩
private theorem row779 : TableAt 779 :=
  ⟨EFL64Table.anchors779, EFL64Table.rows779, by decide +kernel, EFL64Table.valid779⟩

theorem covered : CoversRange TableAt 768 780 := by
  refine fromOffset (Goal := TableAt) (lo := 768) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row768
  · exact row769
  · exact row770
  · exact row771
  · exact row772
  · exact row773
  · exact row774
  · exact row775
  · exact row776
  · exact row777
  · exact row778
  · exact row779

end EFL64Assembly.TableLink0768
