module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0300_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0300
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row300 : TableAt 300 :=
  ⟨EFL64Table.anchors300, EFL64Table.rows300, by decide +kernel, EFL64Table.valid300⟩
private theorem row301 : TableAt 301 :=
  ⟨EFL64Table.anchors301, EFL64Table.rows301, by decide +kernel, EFL64Table.valid301⟩
private theorem row302 : TableAt 302 :=
  ⟨EFL64Table.anchors302, EFL64Table.rows302, by decide +kernel, EFL64Table.valid302⟩
private theorem row303 : TableAt 303 :=
  ⟨EFL64Table.anchors303, EFL64Table.rows303, by decide +kernel, EFL64Table.valid303⟩
private theorem row304 : TableAt 304 :=
  ⟨EFL64Table.anchors304, EFL64Table.rows304, by decide +kernel, EFL64Table.valid304⟩
private theorem row305 : TableAt 305 :=
  ⟨EFL64Table.anchors305, EFL64Table.rows305, by decide +kernel, EFL64Table.valid305⟩
private theorem row306 : TableAt 306 :=
  ⟨EFL64Table.anchors306, EFL64Table.rows306, by decide +kernel, EFL64Table.valid306⟩
private theorem row307 : TableAt 307 :=
  ⟨EFL64Table.anchors307, EFL64Table.rows307, by decide +kernel, EFL64Table.valid307⟩
private theorem row308 : TableAt 308 :=
  ⟨EFL64Table.anchors308, EFL64Table.rows308, by decide +kernel, EFL64Table.valid308⟩
private theorem row309 : TableAt 309 :=
  ⟨EFL64Table.anchors309, EFL64Table.rows309, by decide +kernel, EFL64Table.valid309⟩
private theorem row310 : TableAt 310 :=
  ⟨EFL64Table.anchors310, EFL64Table.rows310, by decide +kernel, EFL64Table.valid310⟩
private theorem row311 : TableAt 311 :=
  ⟨EFL64Table.anchors311, EFL64Table.rows311, by decide +kernel, EFL64Table.valid311⟩

theorem covered : CoversRange TableAt 300 312 := by
  refine fromOffset (Goal := TableAt) (lo := 300) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row300
  · exact row301
  · exact row302
  · exact row303
  · exact row304
  · exact row305
  · exact row306
  · exact row307
  · exact row308
  · exact row309
  · exact row310
  · exact row311

end EFL64Assembly.TableLink0300
