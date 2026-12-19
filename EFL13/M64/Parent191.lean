module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent191
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,5),(2,16),(3,32),(4,2),(5,16),(6,32),(7,1),(8,14),(9,32),(10,8),(11,4),(12,24)]
private theorem fromParent : baseCells (EFL66.models 191) = concreteCells := by decide +kernel
private def links : List Link := [
(1194,#v[2,6,5,4,1,3,0]),
(1243,#v[4,6,3,0,2,5,1]),
(1301,#v[2,6,0,3,4,5,1]),
(1322,#v[4,6,2,0,3,5,1]),
(1298,#v[2,6,0,3,5,4,1]),
(1060,#v[0,6,1,3,5,4,2]),
(1372,#v[3,6,1,2,4,5,0]),
(1300,#v[2,6,0,3,4,5,1]),
(1194,#v[2,5,6,4,1,3,0]),
(1301,#v[2,0,6,3,4,5,1]),
(1243,#v[4,3,6,0,2,5,1]),
(1298,#v[2,0,6,3,5,4,1]),
(1322,#v[4,2,6,0,3,5,1]),
(1060,#v[0,1,6,3,5,4,2]),
(1372,#v[3,1,6,2,4,5,0]),
(1300,#v[2,0,6,3,4,5,1]),
(1192,#v[1,0,2,6,5,4,3]),
(1170,#v[0,1,2,6,5,4,3]),
(1074,#v[5,6,4,2,0,3,1]),
(1241,#v[5,6,3,0,2,4,1]),
(1192,#v[1,2,0,6,5,4,3]),
(1340,#v[0,1,3,6,4,5,2]),
(1363,#v[4,2,6,1,3,5,0]),
(1407,#v[3,0,1,6,4,5,2]),
(1282,#v[0,2,3,6,4,5,1]),
(1245,#v[4,6,3,0,2,5,1]),
(1340,#v[0,3,1,6,4,5,2]),
(1363,#v[4,6,2,1,3,5,0]),
(1331,#v[0,1,3,6,5,4,2]),
(1357,#v[5,2,6,1,4,3,0]),
(1404,#v[3,0,1,6,5,4,2]),
(1191,#v[1,0,2,6,5,4,3]),
(1269,#v[0,2,3,6,5,4,1]),
(1169,#v[0,1,2,6,5,4,3]),
(1331,#v[0,3,1,6,5,4,2]),
(1168,#v[0,1,2,6,5,4,3]),
(1357,#v[5,6,2,1,4,3,0]),
(1191,#v[1,2,0,6,5,4,3]),
(1302,#v[0,1,2,6,5,4,3]),
(1345,#v[0,2,3,6,5,4,1]),
(1332,#v[0,1,3,6,4,5,2]),
(1394,#v[2,0,1,6,5,4,3]),
(1405,#v[3,0,1,6,4,5,2]),
(1302,#v[0,2,1,6,5,4,3]),
(1332,#v[0,3,1,6,4,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 191) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 191 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent191
