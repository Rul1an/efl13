module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent058
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,6),(2,32),(3,8),(4,16),(5,32),(6,2),(7,4),(8,32),(9,25),(10,8),(11,3),(12,16)]
private theorem fromParent : baseCells (EFL66.models 58) = concreteCells := by decide +kernel
private def links : List Link := [
(1178,#v[0,1,2,4,3,5,6]),
(1178,#v[0,1,2,3,4,5,6]),
(1217,#v[6,2,1,4,5,3,0]),
(1161,#v[6,4,3,1,2,5,0]),
(1218,#v[6,2,1,3,4,5,0]),
(1218,#v[6,2,1,4,3,5,0]),
(1109,#v[0,1,2,4,3,5,6]),
(1109,#v[0,1,2,3,4,5,6]),
(1101,#v[0,1,2,3,4,5,6]),
(1165,#v[6,3,4,1,2,5,0]),
(1090,#v[0,1,2,6,3,5,4]),
(1252,#v[1,0,2,4,6,5,3]),
(1252,#v[1,2,0,4,6,5,3]),
(1178,#v[0,2,1,4,3,5,6]),
(1252,#v[1,0,2,6,4,5,3]),
(1252,#v[1,2,0,6,4,5,3]),
(1178,#v[0,2,1,3,4,5,6]),
(1347,#v[3,0,1,6,5,4,2]),
(1248,#v[1,0,2,6,5,4,3]),
(1248,#v[1,2,0,6,5,4,3]),
(1217,#v[6,1,2,4,5,3,0]),
(1245,#v[0,1,2,6,3,5,4]),
(1245,#v[0,2,1,6,3,5,4]),
(1161,#v[6,3,4,1,2,5,0]),
(1350,#v[2,0,1,6,4,5,3]),
(1218,#v[6,1,2,3,4,5,0]),
(1350,#v[2,0,1,4,6,5,3]),
(1218,#v[6,1,2,4,3,5,0]),
(1349,#v[2,0,1,6,4,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 58) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 58 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent058
