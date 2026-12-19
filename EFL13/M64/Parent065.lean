module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent065
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,14),(1,18),(2,0),(3,5),(4,8),(5,32),(6,20),(7,32),(8,9),(9,32),(10,16),(11,0),(12,3)]
private theorem fromParent : baseCells (EFL66.models 65) = concreteCells := by decide +kernel
private def links : List Link := [
(905,#v[0,1,2,3,4,5,6]),
(917,#v[4,1,2,6,0,5,3]),
(1368,#v[0,1,2,3,4,5,6]),
(381,#v[0,1,2,3,4,5,6]),
(776,#v[0,1,6,2,4,5,3]),
(1008,#v[2,6,0,1,3,5,4]),
(682,#v[2,6,0,1,3,5,4]),
(926,#v[0,2,1,6,4,5,3]),
(1218,#v[2,6,0,1,3,5,4]),
(448,#v[0,2,6,1,4,5,3]),
(286,#v[0,1,6,2,5,4,3]),
(572,#v[2,6,1,0,4,5,3]),
(455,#v[0,2,1,6,4,5,3]),
(922,#v[0,2,6,1,4,5,3]),
(767,#v[0,1,6,2,4,5,3]),
(779,#v[0,1,6,2,4,5,3]),
(1265,#v[0,1,6,2,4,5,3]),
(976,#v[3,0,1,6,2,4,5]),
(1008,#v[2,0,6,1,3,5,4]),
(1029,#v[3,0,1,6,2,5,4]),
(1394,#v[3,0,1,6,2,4,5]),
(922,#v[0,6,2,1,4,5,3]),
(682,#v[2,0,6,1,3,5,4]),
(998,#v[2,0,1,6,3,5,4]),
(1030,#v[3,0,1,6,2,5,4]),
(1395,#v[3,0,1,6,2,4,5]),
(767,#v[0,6,1,2,4,5,3]),
(926,#v[0,1,2,6,4,5,3]),
(1218,#v[2,0,6,1,3,5,4]),
(776,#v[0,6,1,2,4,5,3]),
(1028,#v[3,0,1,6,2,5,4]),
(1405,#v[2,0,1,6,3,5,4]),
(1415,#v[3,0,1,6,2,5,4]),
(779,#v[0,6,1,2,4,5,3]),
(1265,#v[0,6,1,2,4,5,3]),
(442,#v[1,3,6,0,5,4,2]),
(450,#v[0,2,6,1,4,5,3]),
(293,#v[0,1,6,2,4,5,3]),
(572,#v[2,1,6,0,4,5,3]),
(562,#v[3,0,1,6,2,5,4]),
(442,#v[1,6,3,0,5,4,2]),
(448,#v[0,6,2,1,4,5,3]),
(450,#v[0,6,2,1,4,5,3]),
(455,#v[0,1,2,6,4,5,3]),
(286,#v[0,6,1,2,5,4,3]),
(561,#v[3,0,1,6,2,5,4]),
(293,#v[0,6,1,2,4,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 65) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 65 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent065
