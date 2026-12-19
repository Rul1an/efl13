module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0096_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0096
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row96 : TableAt 96 :=
  ⟨EFL64Table.anchors96, EFL64Table.rows96, by decide +kernel, EFL64Table.valid96⟩
private theorem row97 : TableAt 97 :=
  ⟨EFL64Table.anchors97, EFL64Table.rows97, by decide +kernel, EFL64Table.valid97⟩
private theorem row98 : TableAt 98 :=
  ⟨EFL64Table.anchors98, EFL64Table.rows98, by decide +kernel, EFL64Table.valid98⟩
private theorem row99 : TableAt 99 :=
  ⟨EFL64Table.anchors99, EFL64Table.rows99, by decide +kernel, EFL64Table.valid99⟩
private theorem row100 : TableAt 100 :=
  ⟨EFL64Table.anchors100, EFL64Table.rows100, by decide +kernel, EFL64Table.valid100⟩
private theorem row101 : TableAt 101 :=
  ⟨EFL64Table.anchors101, EFL64Table.rows101, by decide +kernel, EFL64Table.valid101⟩
private theorem row102 : TableAt 102 :=
  ⟨EFL64Table.anchors102, EFL64Table.rows102, by decide +kernel, EFL64Table.valid102⟩
private theorem row103 : TableAt 103 :=
  ⟨EFL64Table.anchors103, EFL64Table.rows103, by decide +kernel, EFL64Table.valid103⟩
private theorem row104 : TableAt 104 :=
  ⟨EFL64Table.anchors104, EFL64Table.rows104, by decide +kernel, EFL64Table.valid104⟩
private theorem row105 : TableAt 105 :=
  ⟨EFL64Table.anchors105, EFL64Table.rows105, by decide +kernel, EFL64Table.valid105⟩
private theorem row106 : TableAt 106 :=
  ⟨EFL64Table.anchors106, EFL64Table.rows106, by decide +kernel, EFL64Table.valid106⟩
private theorem row107 : TableAt 107 :=
  ⟨EFL64Table.anchors107, EFL64Table.rows107, by decide +kernel, EFL64Table.valid107⟩

theorem covered : CoversRange TableAt 96 108 := by
  refine fromOffset (Goal := TableAt) (lo := 96) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107

end EFL64Assembly.TableLink0096
