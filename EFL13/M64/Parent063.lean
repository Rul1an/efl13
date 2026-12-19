module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent063
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,9),(2,8),(3,14),(4,32),(5,2),(6,4),(7,3),(8,32),(9,16),(10,16),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 63) = concreteCells := by decide +kernel
private def links : List Link := [
(1372,#v[1,3,6,0,5,4,2]),
(1373,#v[0,1,6,2,4,5,3]),
(1372,#v[1,3,6,0,4,5,2]),
(1372,#v[1,0,6,3,5,4,2]),
(1175,#v[0,1,6,2,4,5,3]),
(1372,#v[1,0,6,3,4,5,2]),
(1372,#v[1,0,3,6,5,4,2]),
(1372,#v[1,3,0,6,5,4,2]),
(1175,#v[0,1,2,6,4,5,3]),
(1373,#v[0,1,2,6,4,5,3]),
(1372,#v[1,0,3,6,4,5,2]),
(1372,#v[1,3,0,6,4,5,2]),
(1415,#v[3,0,6,1,5,4,2]),
(1415,#v[3,6,0,1,5,4,2]),
(1372,#v[1,6,3,0,5,4,2]),
(1221,#v[2,6,1,0,4,5,3]),
(1414,#v[2,6,0,1,4,5,3]),
(1415,#v[3,0,6,1,4,5,2]),
(1373,#v[0,6,1,2,4,5,3]),
(1415,#v[3,6,0,1,4,5,2]),
(1372,#v[1,6,3,0,4,5,2]),
(1122,#v[0,1,2,3,4,5,6]),
(1415,#v[3,0,1,6,5,4,2]),
(1221,#v[2,0,6,1,4,5,3]),
(1372,#v[1,6,0,3,5,4,2]),
(1221,#v[2,6,0,1,4,5,3]),
(1175,#v[0,6,1,2,4,5,3]),
(1415,#v[3,0,1,6,4,5,2]),
(1372,#v[1,6,0,3,4,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 63) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 63 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent063
