module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent242
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,4),(2,8),(3,50),(4,32),(5,32),(6,4),(7,8),(8,2),(9,16),(10,16),(11,13),(12,1)]
private theorem fromParent : baseCells (EFL66.models 242) = concreteCells := by decide +kernel
private def links : List Link := [
(1159,#v[6,3,1,2,4,5,0]),
(1158,#v[6,3,1,4,5,2,0]),
(1158,#v[6,3,1,4,2,5,0]),
(1158,#v[6,3,4,1,5,2,0]),
(1158,#v[6,3,4,1,2,5,0]),
(1159,#v[3,6,4,5,1,2,0]),
(1104,#v[6,5,1,2,3,4,0]),
(1125,#v[6,5,1,2,4,3,0]),
(1171,#v[6,3,1,2,4,5,0]),
(1125,#v[6,5,1,2,3,4,0]),
(1219,#v[0,3,6,1,4,5,2]),
(1315,#v[0,3,2,6,4,5,1]),
(1287,#v[4,1,3,5,6,2,0]),
(1125,#v[5,6,3,4,1,2,0]),
(1287,#v[1,4,2,6,5,3,0]),
(1287,#v[4,1,3,5,2,6,0]),
(1333,#v[1,2,3,6,4,5,0]),
(1287,#v[1,4,2,6,3,5,0]),
(1315,#v[0,3,6,2,4,5,1]),
(1287,#v[4,1,5,3,6,2,0]),
(1125,#v[5,6,4,3,1,2,0]),
(1287,#v[1,4,6,2,5,3,0]),
(1287,#v[4,1,5,3,2,6,0]),
(1333,#v[1,2,6,3,4,5,0]),
(1287,#v[1,4,6,2,3,5,0]),
(1219,#v[3,0,4,5,6,1,2]),
(1315,#v[3,0,4,5,6,2,1]),
(1333,#v[2,1,4,5,6,3,0]),
(1104,#v[5,6,3,4,1,2,0]),
(1171,#v[3,6,4,5,1,2,0]),
(1315,#v[3,0,4,5,2,6,1]),
(1333,#v[2,1,4,5,3,6,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 242) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 242 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent242
