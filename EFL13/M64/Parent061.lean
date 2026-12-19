module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent061
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,5),(2,4),(3,6),(4,8),(5,16),(6,16),(7,1),(8,2),(9,8),(10,32),(11,32),(12,56)]
private theorem fromParent : baseCells (EFL66.models 61) = concreteCells := by decide +kernel
private def links : List Link := [
(1219,#v[6,1,2,3,4,5,0]),
(1219,#v[6,1,2,4,3,5,0]),
(1219,#v[6,1,2,4,5,3,0]),
(1069,#v[0,1,2,3,4,5,6]),
(1164,#v[4,5,3,1,2,6,0]),
(1164,#v[4,5,3,1,6,2,0]),
(1164,#v[4,5,3,6,1,2,0]),
(1164,#v[4,3,5,1,2,6,0]),
(1219,#v[6,2,1,3,4,5,0]),
(1164,#v[4,3,5,1,6,2,0]),
(1219,#v[6,2,1,4,3,5,0]),
(1164,#v[4,3,5,6,1,2,0]),
(1219,#v[6,2,1,4,5,3,0]),
(1069,#v[0,2,1,3,4,5,6]),
(1092,#v[1,2,0,4,5,6,3]),
(1328,#v[0,3,1,4,6,5,2]),
(1328,#v[3,0,1,4,6,5,2]),
(1092,#v[1,2,0,4,6,5,3]),
(1328,#v[0,3,1,6,4,5,2]),
(1328,#v[3,0,1,6,4,5,2]),
(1092,#v[1,2,0,6,4,5,3]),
(1343,#v[0,1,2,6,4,5,3]),
(1328,#v[0,3,1,6,5,4,2]),
(1326,#v[0,3,1,6,4,5,2]),
(1328,#v[3,0,1,6,5,4,2]),
(1326,#v[3,0,1,6,4,5,2]),
(1164,#v[3,4,5,1,2,6,0]),
(1219,#v[2,6,1,3,4,5,0]),
(1164,#v[3,4,5,1,6,2,0]),
(1219,#v[2,6,1,4,3,5,0]),
(1164,#v[3,4,5,6,1,2,0]),
(1219,#v[2,6,1,4,5,3,0]),
(1069,#v[2,0,1,3,4,5,6]),
(1092,#v[0,1,2,4,5,6,3]),
(1092,#v[1,0,2,4,5,6,3]),
(1039,#v[0,1,2,6,3,4,5]),
(1328,#v[0,1,3,4,6,5,2]),
(1092,#v[0,1,2,4,6,5,3]),
(1092,#v[1,0,2,4,6,5,3]),
(1328,#v[0,1,3,6,4,5,2]),
(1092,#v[0,1,2,6,4,5,3]),
(1092,#v[1,0,2,6,4,5,3]),
(1328,#v[0,1,3,6,5,4,2]),
(1326,#v[0,1,3,6,4,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 61) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 61 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent061
