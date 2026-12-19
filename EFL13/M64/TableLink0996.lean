module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0996_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0996
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row996 : TableAt 996 :=
  ⟨EFL64Table.anchors996, EFL64Table.rows996, by decide +kernel, EFL64Table.valid996⟩
private theorem row997 : TableAt 997 :=
  ⟨EFL64Table.anchors997, EFL64Table.rows997, by decide +kernel, EFL64Table.valid997⟩
private theorem row998 : TableAt 998 :=
  ⟨EFL64Table.anchors998, EFL64Table.rows998, by decide +kernel, EFL64Table.valid998⟩
private theorem row999 : TableAt 999 :=
  ⟨EFL64Table.anchors999, EFL64Table.rows999, by decide +kernel, EFL64Table.valid999⟩
private theorem row1000 : TableAt 1000 :=
  ⟨EFL64Table.anchors1000, EFL64Table.rows1000, by decide +kernel, EFL64Table.valid1000⟩
private theorem row1001 : TableAt 1001 :=
  ⟨EFL64Table.anchors1001, EFL64Table.rows1001, by decide +kernel, EFL64Table.valid1001⟩
private theorem row1002 : TableAt 1002 :=
  ⟨EFL64Table.anchors1002, EFL64Table.rows1002, by decide +kernel, EFL64Table.valid1002⟩
private theorem row1003 : TableAt 1003 :=
  ⟨EFL64Table.anchors1003, EFL64Table.rows1003, by decide +kernel, EFL64Table.valid1003⟩
private theorem row1004 : TableAt 1004 :=
  ⟨EFL64Table.anchors1004, EFL64Table.rows1004, by decide +kernel, EFL64Table.valid1004⟩
private theorem row1005 : TableAt 1005 :=
  ⟨EFL64Table.anchors1005, EFL64Table.rows1005, by decide +kernel, EFL64Table.valid1005⟩
private theorem row1006 : TableAt 1006 :=
  ⟨EFL64Table.anchors1006, EFL64Table.rows1006, by decide +kernel, EFL64Table.valid1006⟩
private theorem row1007 : TableAt 1007 :=
  ⟨EFL64Table.anchors1007, EFL64Table.rows1007, by decide +kernel, EFL64Table.valid1007⟩

theorem covered : CoversRange TableAt 996 1008 := by
  refine fromOffset (Goal := TableAt) (lo := 996) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row996
  · exact row997
  · exact row998
  · exact row999
  · exact row1000
  · exact row1001
  · exact row1002
  · exact row1003
  · exact row1004
  · exact row1005
  · exact row1006
  · exact row1007

end EFL64Assembly.TableLink0996
