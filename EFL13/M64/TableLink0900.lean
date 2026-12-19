module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0900_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0900
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row900 : TableAt 900 :=
  ⟨EFL64Table.anchors900, EFL64Table.rows900, by decide +kernel, EFL64Table.valid900⟩
private theorem row901 : TableAt 901 :=
  ⟨EFL64Table.anchors901, EFL64Table.rows901, by decide +kernel, EFL64Table.valid901⟩
private theorem row902 : TableAt 902 :=
  ⟨EFL64Table.anchors902, EFL64Table.rows902, by decide +kernel, EFL64Table.valid902⟩
private theorem row903 : TableAt 903 :=
  ⟨EFL64Table.anchors903, EFL64Table.rows903, by decide +kernel, EFL64Table.valid903⟩
private theorem row904 : TableAt 904 :=
  ⟨EFL64Table.anchors904, EFL64Table.rows904, by decide +kernel, EFL64Table.valid904⟩
private theorem row905 : TableAt 905 :=
  ⟨EFL64Table.anchors905, EFL64Table.rows905, by decide +kernel, EFL64Table.valid905⟩
private theorem row906 : TableAt 906 :=
  ⟨EFL64Table.anchors906, EFL64Table.rows906, by decide +kernel, EFL64Table.valid906⟩
private theorem row907 : TableAt 907 :=
  ⟨EFL64Table.anchors907, EFL64Table.rows907, by decide +kernel, EFL64Table.valid907⟩
private theorem row908 : TableAt 908 :=
  ⟨EFL64Table.anchors908, EFL64Table.rows908, by decide +kernel, EFL64Table.valid908⟩
private theorem row909 : TableAt 909 :=
  ⟨EFL64Table.anchors909, EFL64Table.rows909, by decide +kernel, EFL64Table.valid909⟩
private theorem row910 : TableAt 910 :=
  ⟨EFL64Table.anchors910, EFL64Table.rows910, by decide +kernel, EFL64Table.valid910⟩
private theorem row911 : TableAt 911 :=
  ⟨EFL64Table.anchors911, EFL64Table.rows911, by decide +kernel, EFL64Table.valid911⟩

theorem covered : CoversRange TableAt 900 912 := by
  refine fromOffset (Goal := TableAt) (lo := 900) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row900
  · exact row901
  · exact row902
  · exact row903
  · exact row904
  · exact row905
  · exact row906
  · exact row907
  · exact row908
  · exact row909
  · exact row910
  · exact row911

end EFL64Assembly.TableLink0900
