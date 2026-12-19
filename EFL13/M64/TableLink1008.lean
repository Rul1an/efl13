module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch1008_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink1008
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row1008 : TableAt 1008 :=
  ⟨EFL64Table.anchors1008, EFL64Table.rows1008, by decide +kernel, EFL64Table.valid1008⟩
private theorem row1009 : TableAt 1009 :=
  ⟨EFL64Table.anchors1009, EFL64Table.rows1009, by decide +kernel, EFL64Table.valid1009⟩
private theorem row1010 : TableAt 1010 :=
  ⟨EFL64Table.anchors1010, EFL64Table.rows1010, by decide +kernel, EFL64Table.valid1010⟩
private theorem row1011 : TableAt 1011 :=
  ⟨EFL64Table.anchors1011, EFL64Table.rows1011, by decide +kernel, EFL64Table.valid1011⟩
private theorem row1012 : TableAt 1012 :=
  ⟨EFL64Table.anchors1012, EFL64Table.rows1012, by decide +kernel, EFL64Table.valid1012⟩
private theorem row1013 : TableAt 1013 :=
  ⟨EFL64Table.anchors1013, EFL64Table.rows1013, by decide +kernel, EFL64Table.valid1013⟩
private theorem row1014 : TableAt 1014 :=
  ⟨EFL64Table.anchors1014, EFL64Table.rows1014, by decide +kernel, EFL64Table.valid1014⟩
private theorem row1015 : TableAt 1015 :=
  ⟨EFL64Table.anchors1015, EFL64Table.rows1015, by decide +kernel, EFL64Table.valid1015⟩
private theorem row1016 : TableAt 1016 :=
  ⟨EFL64Table.anchors1016, EFL64Table.rows1016, by decide +kernel, EFL64Table.valid1016⟩
private theorem row1017 : TableAt 1017 :=
  ⟨EFL64Table.anchors1017, EFL64Table.rows1017, by decide +kernel, EFL64Table.valid1017⟩
private theorem row1018 : TableAt 1018 :=
  ⟨EFL64Table.anchors1018, EFL64Table.rows1018, by decide +kernel, EFL64Table.valid1018⟩
private theorem row1019 : TableAt 1019 :=
  ⟨EFL64Table.anchors1019, EFL64Table.rows1019, by decide +kernel, EFL64Table.valid1019⟩

theorem covered : CoversRange TableAt 1008 1020 := by
  refine fromOffset (Goal := TableAt) (lo := 1008) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row1008
  · exact row1009
  · exact row1010
  · exact row1011
  · exact row1012
  · exact row1013
  · exact row1014
  · exact row1015
  · exact row1016
  · exact row1017
  · exact row1018
  · exact row1019

end EFL64Assembly.TableLink1008
