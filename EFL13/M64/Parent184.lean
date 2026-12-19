module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent184
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,5),(2,4),(3,28),(4,32),(5,32),(6,2),(7,1),(8,8),(9,16),(10,16),(11,32),(12,10)]
private theorem fromParent : baseCells (EFL66.models 184) = concreteCells := by decide +kernel
private def links : List Link := [
(1308,#v[2,6,1,5,4,3,0]),
(1413,#v[3,4,0,1,6,5,2]),
(1318,#v[2,6,1,4,3,5,0]),
(1063,#v[0,1,2,3,4,5,6]),
(1308,#v[6,2,5,1,4,3,0]),
(1212,#v[6,1,5,4,2,3,0]),
(1318,#v[6,2,4,1,3,5,0]),
(1268,#v[2,0,6,3,5,4,1]),
(1266,#v[4,2,6,0,3,5,1]),
(1197,#v[2,5,6,4,1,3,0]),
(1082,#v[0,2,6,4,5,3,1]),
(1332,#v[3,0,6,2,4,5,1]),
(1281,#v[2,0,6,3,4,5,1]),
(1301,#v[3,4,6,1,2,5,0]),
(1208,#v[2,4,6,3,1,5,0]),
(1293,#v[2,0,4,3,6,5,1]),
(1342,#v[0,3,1,4,6,5,2]),
(1412,#v[3,4,0,1,6,5,2]),
(1310,#v[3,5,0,6,2,4,1]),
(1266,#v[2,4,0,6,3,5,1]),
(1350,#v[0,3,2,6,4,5,1]),
(1356,#v[4,2,3,1,6,5,0]),
(1305,#v[4,3,1,6,2,5,0]),
(1356,#v[2,4,1,3,6,5,0]),
(1340,#v[2,4,1,6,3,5,0]),
(1332,#v[0,3,2,6,4,5,1]),
(1411,#v[3,4,0,1,6,5,2]),
(1301,#v[4,3,1,6,2,5,0]),
(1210,#v[1,0,4,3,6,5,2]),
(1210,#v[0,1,3,4,6,5,2]),
(1336,#v[0,1,3,4,6,5,2]),
(1339,#v[0,1,3,4,6,5,2]),
(1342,#v[3,0,4,1,6,5,2]),
(1259,#v[5,1,6,4,2,3,0]),
(1293,#v[0,2,3,4,6,5,1]),
(1259,#v[1,5,4,6,2,3,0]),
(1268,#v[0,2,3,6,5,4,1]),
(1310,#v[5,3,6,0,2,4,1]),
(1197,#v[5,2,4,6,1,3,0]),
(1350,#v[3,0,6,2,4,5,1]),
(1337,#v[2,0,6,3,4,5,1]),
(1340,#v[4,2,6,1,3,5,0]),
(1305,#v[3,4,6,1,2,5,0]),
(1281,#v[0,2,3,6,4,5,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 184) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 184 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent184
