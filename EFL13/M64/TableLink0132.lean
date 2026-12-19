module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0132_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0132
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row132 : TableAt 132 :=
  ⟨EFL64Table.anchors132, EFL64Table.rows132, by decide +kernel, EFL64Table.valid132⟩
private theorem row133 : TableAt 133 :=
  ⟨EFL64Table.anchors133, EFL64Table.rows133, by decide +kernel, EFL64Table.valid133⟩
private theorem row134 : TableAt 134 :=
  ⟨EFL64Table.anchors134, EFL64Table.rows134, by decide +kernel, EFL64Table.valid134⟩
private theorem row135 : TableAt 135 :=
  ⟨EFL64Table.anchors135, EFL64Table.rows135, by decide +kernel, EFL64Table.valid135⟩
private theorem row136 : TableAt 136 :=
  ⟨EFL64Table.anchors136, EFL64Table.rows136, by decide +kernel, EFL64Table.valid136⟩
private theorem row137 : TableAt 137 :=
  ⟨EFL64Table.anchors137, EFL64Table.rows137, by decide +kernel, EFL64Table.valid137⟩
private theorem row138 : TableAt 138 :=
  ⟨EFL64Table.anchors138, EFL64Table.rows138, by decide +kernel, EFL64Table.valid138⟩
private theorem row139 : TableAt 139 :=
  ⟨EFL64Table.anchors139, EFL64Table.rows139, by decide +kernel, EFL64Table.valid139⟩
private theorem row140 : TableAt 140 :=
  ⟨EFL64Table.anchors140, EFL64Table.rows140, by decide +kernel, EFL64Table.valid140⟩
private theorem row141 : TableAt 141 :=
  ⟨EFL64Table.anchors141, EFL64Table.rows141, by decide +kernel, EFL64Table.valid141⟩
private theorem row142 : TableAt 142 :=
  ⟨EFL64Table.anchors142, EFL64Table.rows142, by decide +kernel, EFL64Table.valid142⟩
private theorem row143 : TableAt 143 :=
  ⟨EFL64Table.anchors143, EFL64Table.rows143, by decide +kernel, EFL64Table.valid143⟩

theorem covered : CoversRange TableAt 132 144 := by
  refine fromOffset (Goal := TableAt) (lo := 132) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140
  · exact row141
  · exact row142
  · exact row143

end EFL64Assembly.TableLink0132
