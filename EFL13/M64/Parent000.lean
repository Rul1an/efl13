module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent000
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,6),(1,9),(2,16),(3,32),(4,3),(5,8),(6,16),(7,5),(8,32),(9,10),(10,4),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 0) = concreteCells := by decide +kernel
private def links : List Link := [
(1296,#v[0,1,2,3,5,4,6]),
(1296,#v[0,1,2,3,4,5,6]),
(1230,#v[0,1,3,2,4,5,6]),
(1302,#v[0,1,2,3,5,4,6]),
(1302,#v[0,1,2,3,4,5,6]),
(1230,#v[1,0,2,3,4,5,6]),
(1302,#v[1,0,3,2,5,4,6]),
(1302,#v[1,0,3,2,4,5,6]),
(1378,#v[0,1,2,3,4,5,6]),
(1246,#v[0,1,2,3,4,5,6]),
(1230,#v[1,0,3,2,4,5,6]),
(1230,#v[0,1,2,3,4,5,6]),
(1246,#v[0,1,3,2,4,5,6]),
(1394,#v[0,1,2,3,5,4,6]),
(1394,#v[0,1,3,2,5,4,6]),
(1302,#v[1,0,2,3,5,4,6]),
(1346,#v[0,1,2,3,5,4,6]),
(1296,#v[0,1,3,2,5,4,6]),
(1302,#v[0,1,3,2,5,4,6]),
(1394,#v[0,1,2,3,4,5,6]),
(1394,#v[0,1,3,2,4,5,6]),
(1302,#v[1,0,2,3,4,5,6]),
(1346,#v[0,1,2,3,4,5,6]),
(1296,#v[0,1,3,2,4,5,6]),
(1302,#v[0,1,3,2,4,5,6]),
(1414,#v[6,0,2,3,4,5,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 0) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 0 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent000
