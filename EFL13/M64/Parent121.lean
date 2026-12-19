module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent121
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,4),(1,5),(2,2),(3,8),(4,9),(5,48),(6,32),(7,4),(8,18),(9,3),(10,8),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 121) = concreteCells := by decide +kernel
private def links : List Link := [
(1173,#v[0,3,1,2,6,5,4]),
(1408,#v[0,2,3,6,4,5,1]),
(1306,#v[3,0,4,5,2,6,1]),
(1209,#v[6,2,3,5,4,1,0]),
(1324,#v[6,2,4,5,0,3,1]),
(1143,#v[0,3,1,2,5,6,4]),
(1144,#v[4,6,1,2,5,3,0]),
(1141,#v[0,3,1,2,6,5,4]),
(1379,#v[0,6,2,3,5,4,1]),
(1142,#v[0,3,1,2,6,5,4]),
(1390,#v[0,3,2,6,4,5,1]),
(1389,#v[0,3,2,6,5,4,1]),
(1392,#v[0,3,2,6,4,5,1]),
(1397,#v[1,4,2,6,3,5,0]),
(1375,#v[0,6,2,3,5,4,1]),
(1187,#v[4,6,3,5,2,1,0]),
(1381,#v[1,6,2,4,5,3,0]),
(1236,#v[6,3,4,5,0,2,1]),
(1258,#v[6,2,4,5,0,3,1]),
(1408,#v[0,2,6,3,4,5,1]),
(1367,#v[1,0,6,4,3,5,2]),
(1370,#v[2,0,6,5,3,4,1]),
(1354,#v[3,0,6,5,2,4,1]),
(1390,#v[0,3,6,2,4,5,1]),
(1389,#v[0,3,6,2,5,4,1]),
(1392,#v[0,3,6,2,4,5,1]),
(1397,#v[1,4,6,2,3,5,0]),
(1193,#v[3,6,5,4,2,1,0]),
(1224,#v[6,4,3,5,1,2,0]),
(1306,#v[3,0,5,4,2,6,1]),
(1209,#v[6,2,5,3,4,1,0]),
(1324,#v[6,2,5,4,0,3,1]),
(1367,#v[1,0,4,6,3,5,2]),
(1370,#v[2,0,5,6,3,4,1]),
(1354,#v[3,0,5,6,2,4,1]),
(1246,#v[6,3,4,5,0,2,1]),
(1375,#v[0,6,3,2,5,4,1]),
(1187,#v[4,6,5,3,2,1,0]),
(1381,#v[1,6,4,2,5,3,0]),
(1236,#v[6,3,5,4,0,2,1]),
(1258,#v[6,2,5,4,0,3,1]),
(1193,#v[3,6,4,5,2,1,0]),
(1224,#v[6,4,5,3,1,2,0]),
(1230,#v[6,3,4,5,0,2,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 121) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 121 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent121
