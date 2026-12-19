module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent025
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,18),(1,28),(2,0),(3,32),(4,32),(5,0),(6,5),(7,16),(8,0),(9,3),(10,40),(11,6),(12,9)]
private theorem fromParent : baseCells (EFL66.models 25) = concreteCells := by decide +kernel
private def links : List Link := [
(349,#v[0,2,1,3,6,5,4]),
(877,#v[0,2,1,3,6,5,4]),
(475,#v[0,1,2,3,4,5,6]),
(348,#v[0,2,1,3,6,5,4]),
(319,#v[0,2,1,6,4,5,3]),
(149,#v[0,1,2,3,4,5,6]),
(71,#v[0,2,1,6,4,5,3]),
(148,#v[0,1,2,3,4,5,6]),
(334,#v[0,1,2,3,4,5,6]),
(881,#v[0,1,2,3,4,5,6]),
(571,#v[0,1,2,3,4,5,6]),
(190,#v[0,1,2,3,4,5,6]),
(929,#v[0,3,1,2,6,4,5]),
(469,#v[0,1,2,3,4,5,6]),
(413,#v[3,0,1,6,2,5,4]),
(570,#v[0,1,2,3,4,5,6]),
(426,#v[0,1,2,3,4,5,6]),
(312,#v[2,0,1,6,3,5,4]),
(952,#v[0,1,2,3,4,5,6]),
(927,#v[3,0,1,6,2,5,4]),
(1302,#v[3,0,1,6,2,5,4]),
(1038,#v[0,1,2,3,4,5,6]),
(782,#v[3,0,1,6,2,4,5]),
(937,#v[0,1,2,3,4,5,6]),
(835,#v[2,0,1,6,3,5,4]),
(425,#v[3,0,2,6,1,5,4]),
(468,#v[0,1,2,3,4,5,6]),
(533,#v[4,2,1,6,0,5,3]),
(412,#v[3,0,1,6,2,5,4]),
(293,#v[4,1,6,3,0,5,2]),
(342,#v[2,0,1,6,3,5,4]),
(569,#v[0,1,2,3,4,5,6]),
(424,#v[0,1,2,3,4,5,6]),
(455,#v[0,1,2,3,4,5,6]),
(157,#v[4,1,2,6,0,5,3]),
(203,#v[4,2,1,6,0,5,3]),
(125,#v[5,2,6,3,0,4,1]),
(64,#v[2,0,1,6,3,5,4]),
(126,#v[0,1,2,3,4,5,6]),
(156,#v[4,1,2,6,0,5,3]),
(201,#v[4,2,1,6,0,5,3]),
(129,#v[4,1,6,3,0,5,2]),
(133,#v[4,1,6,3,0,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 25) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 25 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent025
