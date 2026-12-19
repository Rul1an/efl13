module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0240_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0240
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row240 : TableAt 240 :=
  ⟨EFL64Table.anchors240, EFL64Table.rows240, by decide +kernel, EFL64Table.valid240⟩
private theorem row241 : TableAt 241 :=
  ⟨EFL64Table.anchors241, EFL64Table.rows241, by decide +kernel, EFL64Table.valid241⟩
private theorem row242 : TableAt 242 :=
  ⟨EFL64Table.anchors242, EFL64Table.rows242, by decide +kernel, EFL64Table.valid242⟩
private theorem row243 : TableAt 243 :=
  ⟨EFL64Table.anchors243, EFL64Table.rows243, by decide +kernel, EFL64Table.valid243⟩
private theorem row244 : TableAt 244 :=
  ⟨EFL64Table.anchors244, EFL64Table.rows244, by decide +kernel, EFL64Table.valid244⟩
private theorem row245 : TableAt 245 :=
  ⟨EFL64Table.anchors245, EFL64Table.rows245, by decide +kernel, EFL64Table.valid245⟩
private theorem row246 : TableAt 246 :=
  ⟨EFL64Table.anchors246, EFL64Table.rows246, by decide +kernel, EFL64Table.valid246⟩
private theorem row247 : TableAt 247 :=
  ⟨EFL64Table.anchors247, EFL64Table.rows247, by decide +kernel, EFL64Table.valid247⟩
private theorem row248 : TableAt 248 :=
  ⟨EFL64Table.anchors248, EFL64Table.rows248, by decide +kernel, EFL64Table.valid248⟩
private theorem row249 : TableAt 249 :=
  ⟨EFL64Table.anchors249, EFL64Table.rows249, by decide +kernel, EFL64Table.valid249⟩
private theorem row250 : TableAt 250 :=
  ⟨EFL64Table.anchors250, EFL64Table.rows250, by decide +kernel, EFL64Table.valid250⟩
private theorem row251 : TableAt 251 :=
  ⟨EFL64Table.anchors251, EFL64Table.rows251, by decide +kernel, EFL64Table.valid251⟩

theorem covered : CoversRange TableAt 240 252 := by
  refine fromOffset (Goal := TableAt) (lo := 240) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row240
  · exact row241
  · exact row242
  · exact row243
  · exact row244
  · exact row245
  · exact row246
  · exact row247
  · exact row248
  · exact row249
  · exact row250
  · exact row251

end EFL64Assembly.TableLink0240
