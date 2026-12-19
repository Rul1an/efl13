module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0156_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0156
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row156 : TableAt 156 :=
  ⟨EFL64Table.anchors156, EFL64Table.rows156, by decide +kernel, EFL64Table.valid156⟩
private theorem row157 : TableAt 157 :=
  ⟨EFL64Table.anchors157, EFL64Table.rows157, by decide +kernel, EFL64Table.valid157⟩
private theorem row158 : TableAt 158 :=
  ⟨EFL64Table.anchors158, EFL64Table.rows158, by decide +kernel, EFL64Table.valid158⟩
private theorem row159 : TableAt 159 :=
  ⟨EFL64Table.anchors159, EFL64Table.rows159, by decide +kernel, EFL64Table.valid159⟩
private theorem row160 : TableAt 160 :=
  ⟨EFL64Table.anchors160, EFL64Table.rows160, by decide +kernel, EFL64Table.valid160⟩
private theorem row161 : TableAt 161 :=
  ⟨EFL64Table.anchors161, EFL64Table.rows161, by decide +kernel, EFL64Table.valid161⟩
private theorem row162 : TableAt 162 :=
  ⟨EFL64Table.anchors162, EFL64Table.rows162, by decide +kernel, EFL64Table.valid162⟩
private theorem row163 : TableAt 163 :=
  ⟨EFL64Table.anchors163, EFL64Table.rows163, by decide +kernel, EFL64Table.valid163⟩
private theorem row164 : TableAt 164 :=
  ⟨EFL64Table.anchors164, EFL64Table.rows164, by decide +kernel, EFL64Table.valid164⟩
private theorem row165 : TableAt 165 :=
  ⟨EFL64Table.anchors165, EFL64Table.rows165, by decide +kernel, EFL64Table.valid165⟩
private theorem row166 : TableAt 166 :=
  ⟨EFL64Table.anchors166, EFL64Table.rows166, by decide +kernel, EFL64Table.valid166⟩
private theorem row167 : TableAt 167 :=
  ⟨EFL64Table.anchors167, EFL64Table.rows167, by decide +kernel, EFL64Table.valid167⟩

theorem covered : CoversRange TableAt 156 168 := by
  refine fromOffset (Goal := TableAt) (lo := 156) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row156
  · exact row157
  · exact row158
  · exact row159
  · exact row160
  · exact row161
  · exact row162
  · exact row163
  · exact row164
  · exact row165
  · exact row166
  · exact row167

end EFL64Assembly.TableLink0156
