module
public import EFL13.M64.AssemblyCore
public import EFL13.M64.Batch0852_12
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace EFL64Assembly.TableLink0852
open EFL64Geometry

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem row852 : TableAt 852 :=
  ⟨EFL64Table.anchors852, EFL64Table.rows852, by decide +kernel, EFL64Table.valid852⟩
private theorem row853 : TableAt 853 :=
  ⟨EFL64Table.anchors853, EFL64Table.rows853, by decide +kernel, EFL64Table.valid853⟩
private theorem row854 : TableAt 854 :=
  ⟨EFL64Table.anchors854, EFL64Table.rows854, by decide +kernel, EFL64Table.valid854⟩
private theorem row855 : TableAt 855 :=
  ⟨EFL64Table.anchors855, EFL64Table.rows855, by decide +kernel, EFL64Table.valid855⟩
private theorem row856 : TableAt 856 :=
  ⟨EFL64Table.anchors856, EFL64Table.rows856, by decide +kernel, EFL64Table.valid856⟩
private theorem row857 : TableAt 857 :=
  ⟨EFL64Table.anchors857, EFL64Table.rows857, by decide +kernel, EFL64Table.valid857⟩
private theorem row858 : TableAt 858 :=
  ⟨EFL64Table.anchors858, EFL64Table.rows858, by decide +kernel, EFL64Table.valid858⟩
private theorem row859 : TableAt 859 :=
  ⟨EFL64Table.anchors859, EFL64Table.rows859, by decide +kernel, EFL64Table.valid859⟩
private theorem row860 : TableAt 860 :=
  ⟨EFL64Table.anchors860, EFL64Table.rows860, by decide +kernel, EFL64Table.valid860⟩
private theorem row861 : TableAt 861 :=
  ⟨EFL64Table.anchors861, EFL64Table.rows861, by decide +kernel, EFL64Table.valid861⟩
private theorem row862 : TableAt 862 :=
  ⟨EFL64Table.anchors862, EFL64Table.rows862, by decide +kernel, EFL64Table.valid862⟩
private theorem row863 : TableAt 863 :=
  ⟨EFL64Table.anchors863, EFL64Table.rows863, by decide +kernel, EFL64Table.valid863⟩

theorem covered : CoversRange TableAt 852 864 := by
  refine fromOffset (Goal := TableAt) (lo := 852) (width := 12) (by decide) ?_
  intro j
  fin_cases j
  · exact row852
  · exact row853
  · exact row854
  · exact row855
  · exact row856
  · exact row857
  · exact row858
  · exact row859
  · exact row860
  · exact row861
  · exact row862
  · exact row863

end EFL64Assembly.TableLink0852
