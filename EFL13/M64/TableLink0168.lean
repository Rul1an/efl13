module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0168_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0168
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row168 : TableAt 168 :=
  ⟨EFL64Table.anchors168, EFL64Table.rows168, by decide +kernel, EFL64Table.valid168⟩
private theorem row169 : TableAt 169 :=
  ⟨EFL64Table.anchors169, EFL64Table.rows169, by decide +kernel, EFL64Table.valid169⟩
private theorem row170 : TableAt 170 :=
  ⟨EFL64Table.anchors170, EFL64Table.rows170, by decide +kernel, EFL64Table.valid170⟩
private theorem row171 : TableAt 171 :=
  ⟨EFL64Table.anchors171, EFL64Table.rows171, by decide +kernel, EFL64Table.valid171⟩
private theorem row172 : TableAt 172 :=
  ⟨EFL64Table.anchors172, EFL64Table.rows172, by decide +kernel, EFL64Table.valid172⟩
private theorem row173 : TableAt 173 :=
  ⟨EFL64Table.anchors173, EFL64Table.rows173, by decide +kernel, EFL64Table.valid173⟩
private theorem row174 : TableAt 174 :=
  ⟨EFL64Table.anchors174, EFL64Table.rows174, by decide +kernel, EFL64Table.valid174⟩
private theorem row175 : TableAt 175 :=
  ⟨EFL64Table.anchors175, EFL64Table.rows175, by decide +kernel, EFL64Table.valid175⟩
private theorem row176 : TableAt 176 :=
  ⟨EFL64Table.anchors176, EFL64Table.rows176, by decide +kernel, EFL64Table.valid176⟩
private theorem row177 : TableAt 177 :=
  ⟨EFL64Table.anchors177, EFL64Table.rows177, by decide +kernel, EFL64Table.valid177⟩
private theorem row178 : TableAt 178 :=
  ⟨EFL64Table.anchors178, EFL64Table.rows178, by decide +kernel, EFL64Table.valid178⟩
private theorem row179 : TableAt 179 :=
  ⟨EFL64Table.anchors179, EFL64Table.rows179, by decide +kernel, EFL64Table.valid179⟩

theorem covered : CoversRange TableAt 168 180 := by
  refine fromOffset (Goal := TableAt) (lo := 168) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row168
  · exact row169
  · exact row170
  · exact row171
  · exact row172
  · exact row173
  · exact row174
  · exact row175
  · exact row176
  · exact row177
  · exact row178
  · exact row179

end EFL64Assembly.TableLink0168
