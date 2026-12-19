module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0924_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0924
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row924 : TableAt 924 :=
  ⟨EFL64Table.anchors924, EFL64Table.rows924, by decide +kernel, EFL64Table.valid924⟩
private theorem row925 : TableAt 925 :=
  ⟨EFL64Table.anchors925, EFL64Table.rows925, by decide +kernel, EFL64Table.valid925⟩
private theorem row926 : TableAt 926 :=
  ⟨EFL64Table.anchors926, EFL64Table.rows926, by decide +kernel, EFL64Table.valid926⟩
private theorem row927 : TableAt 927 :=
  ⟨EFL64Table.anchors927, EFL64Table.rows927, by decide +kernel, EFL64Table.valid927⟩
private theorem row928 : TableAt 928 :=
  ⟨EFL64Table.anchors928, EFL64Table.rows928, by decide +kernel, EFL64Table.valid928⟩
private theorem row929 : TableAt 929 :=
  ⟨EFL64Table.anchors929, EFL64Table.rows929, by decide +kernel, EFL64Table.valid929⟩
private theorem row930 : TableAt 930 :=
  ⟨EFL64Table.anchors930, EFL64Table.rows930, by decide +kernel, EFL64Table.valid930⟩
private theorem row931 : TableAt 931 :=
  ⟨EFL64Table.anchors931, EFL64Table.rows931, by decide +kernel, EFL64Table.valid931⟩
private theorem row932 : TableAt 932 :=
  ⟨EFL64Table.anchors932, EFL64Table.rows932, by decide +kernel, EFL64Table.valid932⟩
private theorem row933 : TableAt 933 :=
  ⟨EFL64Table.anchors933, EFL64Table.rows933, by decide +kernel, EFL64Table.valid933⟩
private theorem row934 : TableAt 934 :=
  ⟨EFL64Table.anchors934, EFL64Table.rows934, by decide +kernel, EFL64Table.valid934⟩
private theorem row935 : TableAt 935 :=
  ⟨EFL64Table.anchors935, EFL64Table.rows935, by decide +kernel, EFL64Table.valid935⟩

theorem covered : CoversRange TableAt 924 936 := by
  refine fromOffset (Goal := TableAt) (lo := 924) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row924
  · exact row925
  · exact row926
  · exact row927
  · exact row928
  · exact row929
  · exact row930
  · exact row931
  · exact row932
  · exact row933
  · exact row934
  · exact row935

end EFL64Assembly.TableLink0924
