module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1296_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1296
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1296 : TableAt 1296 :=
  ⟨EFL64Table.anchors1296, EFL64Table.rows1296, by decide +kernel, EFL64Table.valid1296⟩
private theorem row1297 : TableAt 1297 :=
  ⟨EFL64Table.anchors1297, EFL64Table.rows1297, by decide +kernel, EFL64Table.valid1297⟩
private theorem row1298 : TableAt 1298 :=
  ⟨EFL64Table.anchors1298, EFL64Table.rows1298, by decide +kernel, EFL64Table.valid1298⟩
private theorem row1299 : TableAt 1299 :=
  ⟨EFL64Table.anchors1299, EFL64Table.rows1299, by decide +kernel, EFL64Table.valid1299⟩
private theorem row1300 : TableAt 1300 :=
  ⟨EFL64Table.anchors1300, EFL64Table.rows1300, by decide +kernel, EFL64Table.valid1300⟩
private theorem row1301 : TableAt 1301 :=
  ⟨EFL64Table.anchors1301, EFL64Table.rows1301, by decide +kernel, EFL64Table.valid1301⟩
private theorem row1302 : TableAt 1302 :=
  ⟨EFL64Table.anchors1302, EFL64Table.rows1302, by decide +kernel, EFL64Table.valid1302⟩
private theorem row1303 : TableAt 1303 :=
  ⟨EFL64Table.anchors1303, EFL64Table.rows1303, by decide +kernel, EFL64Table.valid1303⟩
private theorem row1304 : TableAt 1304 :=
  ⟨EFL64Table.anchors1304, EFL64Table.rows1304, by decide +kernel, EFL64Table.valid1304⟩
private theorem row1305 : TableAt 1305 :=
  ⟨EFL64Table.anchors1305, EFL64Table.rows1305, by decide +kernel, EFL64Table.valid1305⟩
private theorem row1306 : TableAt 1306 :=
  ⟨EFL64Table.anchors1306, EFL64Table.rows1306, by decide +kernel, EFL64Table.valid1306⟩
private theorem row1307 : TableAt 1307 :=
  ⟨EFL64Table.anchors1307, EFL64Table.rows1307, by decide +kernel, EFL64Table.valid1307⟩

theorem covered : CoversRange TableAt 1296 1308 := by
  refine fromOffset (Goal := TableAt) (lo := 1296) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1296
  · exact row1297
  · exact row1298
  · exact row1299
  · exact row1300
  · exact row1301
  · exact row1302
  · exact row1303
  · exact row1304
  · exact row1305
  · exact row1306
  · exact row1307

end EFL64Assembly.TableLink1296
