module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0180_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0180
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row180 : TableAt 180 :=
  ⟨EFL64Table.anchors180, EFL64Table.rows180, by decide +kernel, EFL64Table.valid180⟩
private theorem row181 : TableAt 181 :=
  ⟨EFL64Table.anchors181, EFL64Table.rows181, by decide +kernel, EFL64Table.valid181⟩
private theorem row182 : TableAt 182 :=
  ⟨EFL64Table.anchors182, EFL64Table.rows182, by decide +kernel, EFL64Table.valid182⟩
private theorem row183 : TableAt 183 :=
  ⟨EFL64Table.anchors183, EFL64Table.rows183, by decide +kernel, EFL64Table.valid183⟩
private theorem row184 : TableAt 184 :=
  ⟨EFL64Table.anchors184, EFL64Table.rows184, by decide +kernel, EFL64Table.valid184⟩
private theorem row185 : TableAt 185 :=
  ⟨EFL64Table.anchors185, EFL64Table.rows185, by decide +kernel, EFL64Table.valid185⟩
private theorem row186 : TableAt 186 :=
  ⟨EFL64Table.anchors186, EFL64Table.rows186, by decide +kernel, EFL64Table.valid186⟩
private theorem row187 : TableAt 187 :=
  ⟨EFL64Table.anchors187, EFL64Table.rows187, by decide +kernel, EFL64Table.valid187⟩
private theorem row188 : TableAt 188 :=
  ⟨EFL64Table.anchors188, EFL64Table.rows188, by decide +kernel, EFL64Table.valid188⟩
private theorem row189 : TableAt 189 :=
  ⟨EFL64Table.anchors189, EFL64Table.rows189, by decide +kernel, EFL64Table.valid189⟩
private theorem row190 : TableAt 190 :=
  ⟨EFL64Table.anchors190, EFL64Table.rows190, by decide +kernel, EFL64Table.valid190⟩
private theorem row191 : TableAt 191 :=
  ⟨EFL64Table.anchors191, EFL64Table.rows191, by decide +kernel, EFL64Table.valid191⟩

theorem covered : CoversRange TableAt 180 192 := by
  refine fromOffset (Goal := TableAt) (lo := 180) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row180
  · exact row181
  · exact row182
  · exact row183
  · exact row184
  · exact row185
  · exact row186
  · exact row187
  · exact row188
  · exact row189
  · exact row190
  · exact row191

end EFL64Assembly.TableLink0180
