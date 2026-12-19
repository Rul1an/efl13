module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0960_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0960
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row960 : TableAt 960 :=
  ⟨EFL64Table.anchors960, EFL64Table.rows960, by decide +kernel, EFL64Table.valid960⟩
private theorem row961 : TableAt 961 :=
  ⟨EFL64Table.anchors961, EFL64Table.rows961, by decide +kernel, EFL64Table.valid961⟩
private theorem row962 : TableAt 962 :=
  ⟨EFL64Table.anchors962, EFL64Table.rows962, by decide +kernel, EFL64Table.valid962⟩
private theorem row963 : TableAt 963 :=
  ⟨EFL64Table.anchors963, EFL64Table.rows963, by decide +kernel, EFL64Table.valid963⟩
private theorem row964 : TableAt 964 :=
  ⟨EFL64Table.anchors964, EFL64Table.rows964, by decide +kernel, EFL64Table.valid964⟩
private theorem row965 : TableAt 965 :=
  ⟨EFL64Table.anchors965, EFL64Table.rows965, by decide +kernel, EFL64Table.valid965⟩
private theorem row966 : TableAt 966 :=
  ⟨EFL64Table.anchors966, EFL64Table.rows966, by decide +kernel, EFL64Table.valid966⟩
private theorem row967 : TableAt 967 :=
  ⟨EFL64Table.anchors967, EFL64Table.rows967, by decide +kernel, EFL64Table.valid967⟩
private theorem row968 : TableAt 968 :=
  ⟨EFL64Table.anchors968, EFL64Table.rows968, by decide +kernel, EFL64Table.valid968⟩
private theorem row969 : TableAt 969 :=
  ⟨EFL64Table.anchors969, EFL64Table.rows969, by decide +kernel, EFL64Table.valid969⟩
private theorem row970 : TableAt 970 :=
  ⟨EFL64Table.anchors970, EFL64Table.rows970, by decide +kernel, EFL64Table.valid970⟩
private theorem row971 : TableAt 971 :=
  ⟨EFL64Table.anchors971, EFL64Table.rows971, by decide +kernel, EFL64Table.valid971⟩

theorem covered : CoversRange TableAt 960 972 := by
  refine fromOffset (Goal := TableAt) (lo := 960) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row960
  · exact row961
  · exact row962
  · exact row963
  · exact row964
  · exact row965
  · exact row966
  · exact row967
  · exact row968
  · exact row969
  · exact row970
  · exact row971

end EFL64Assembly.TableLink0960
