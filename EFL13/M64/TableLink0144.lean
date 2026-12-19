module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0144_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0144
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row144 : TableAt 144 :=
  ⟨EFL64Table.anchors144, EFL64Table.rows144, by decide +kernel, EFL64Table.valid144⟩
private theorem row145 : TableAt 145 :=
  ⟨EFL64Table.anchors145, EFL64Table.rows145, by decide +kernel, EFL64Table.valid145⟩
private theorem row146 : TableAt 146 :=
  ⟨EFL64Table.anchors146, EFL64Table.rows146, by decide +kernel, EFL64Table.valid146⟩
private theorem row147 : TableAt 147 :=
  ⟨EFL64Table.anchors147, EFL64Table.rows147, by decide +kernel, EFL64Table.valid147⟩
private theorem row148 : TableAt 148 :=
  ⟨EFL64Table.anchors148, EFL64Table.rows148, by decide +kernel, EFL64Table.valid148⟩
private theorem row149 : TableAt 149 :=
  ⟨EFL64Table.anchors149, EFL64Table.rows149, by decide +kernel, EFL64Table.valid149⟩
private theorem row150 : TableAt 150 :=
  ⟨EFL64Table.anchors150, EFL64Table.rows150, by decide +kernel, EFL64Table.valid150⟩
private theorem row151 : TableAt 151 :=
  ⟨EFL64Table.anchors151, EFL64Table.rows151, by decide +kernel, EFL64Table.valid151⟩
private theorem row152 : TableAt 152 :=
  ⟨EFL64Table.anchors152, EFL64Table.rows152, by decide +kernel, EFL64Table.valid152⟩
private theorem row153 : TableAt 153 :=
  ⟨EFL64Table.anchors153, EFL64Table.rows153, by decide +kernel, EFL64Table.valid153⟩
private theorem row154 : TableAt 154 :=
  ⟨EFL64Table.anchors154, EFL64Table.rows154, by decide +kernel, EFL64Table.valid154⟩
private theorem row155 : TableAt 155 :=
  ⟨EFL64Table.anchors155, EFL64Table.rows155, by decide +kernel, EFL64Table.valid155⟩

theorem covered : CoversRange TableAt 144 156 := by
  refine fromOffset (Goal := TableAt) (lo := 144) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row144
  · exact row145
  · exact row146
  · exact row147
  · exact row148
  · exact row149
  · exact row150
  · exact row151
  · exact row152
  · exact row153
  · exact row154
  · exact row155

end EFL64Assembly.TableLink0144
