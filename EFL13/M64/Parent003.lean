module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent003
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,10),(2,32),(3,0),(4,16),(5,32),(6,6),(7,8),(8,16),(9,5),(10,32),(11,3),(12,20)]
private theorem fromParent : baseCells (EFL66.models 3) = concreteCells := by decide +kernel
private def links : List Link := [
(1331,#v[1,0,2,3,4,5,6]),
(846,#v[1,0,2,3,4,5,6]),
(920,#v[0,1,2,3,4,5,6]),
(835,#v[1,0,2,3,4,5,6]),
(1340,#v[1,0,2,3,4,5,6]),
(1372,#v[0,1,2,3,4,5,6]),
(1332,#v[1,0,2,3,4,5,6]),
(922,#v[0,1,2,3,4,5,6]),
(1331,#v[0,1,2,3,4,5,6]),
(846,#v[0,1,2,3,4,5,6]),
(920,#v[1,0,2,3,4,5,6]),
(835,#v[0,1,2,3,4,5,6]),
(1340,#v[0,1,2,3,4,5,6]),
(1372,#v[1,0,2,3,4,5,6]),
(1332,#v[0,1,2,3,4,5,6]),
(922,#v[1,0,2,3,4,5,6]),
(1329,#v[0,1,2,3,4,5,6]),
(1361,#v[0,1,2,3,4,5,6]),
(1348,#v[0,1,2,3,4,5,6]),
(1361,#v[1,0,2,3,4,5,6]),
(1404,#v[0,1,2,3,4,5,6]),
(1327,#v[0,1,2,3,4,5,6]),
(898,#v[0,1,2,3,4,5,6]),
(870,#v[0,1,2,3,4,5,6]),
(898,#v[1,0,2,3,4,5,6]),
(996,#v[0,1,2,3,4,5,6]),
(927,#v[3,1,6,0,5,4,2]),
(927,#v[1,3,6,0,5,4,2]),
(1019,#v[0,1,2,3,4,5,6]),
(864,#v[0,1,2,3,4,5,6]),
(993,#v[0,1,2,3,4,5,6]),
(1363,#v[0,1,2,3,4,5,6]),
(1353,#v[0,1,3,2,6,5,4]),
(1363,#v[1,0,2,3,4,5,6]),
(1407,#v[0,1,2,3,4,5,6]),
(1302,#v[3,1,6,0,5,4,2]),
(1302,#v[1,3,6,0,5,4,2]),
(1415,#v[0,1,2,3,4,5,6]),
(1350,#v[0,1,2,3,4,5,6]),
(1405,#v[0,1,2,3,4,5,6]),
(928,#v[3,1,6,0,4,5,2]),
(928,#v[1,3,6,0,4,5,2]),
(1029,#v[0,1,2,3,4,5,6]),
(1023,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 3) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 3 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent003
