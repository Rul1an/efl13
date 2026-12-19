module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent249
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,1),(1,2),(2,8),(3,32),(4,16),(5,1),(6,4),(7,8),(8,4),(9,32),(10,63),(11,16),(12,2)]
private theorem fromParent : baseCells (EFL66.models 249) = concreteCells := by decide +kernel
private def links : List Link := [
(1115,#v[1,2,6,3,4,5,0]),
(1115,#v[1,2,6,4,5,3,0]),
(1115,#v[1,2,6,4,3,5,0]),
(1115,#v[1,2,3,6,4,5,0]),
(1115,#v[1,6,4,2,5,3,0]),
(1115,#v[1,6,4,2,3,5,0]),
(1115,#v[1,6,2,3,4,5,0]),
(1115,#v[1,6,4,5,2,3,0]),
(1115,#v[1,6,2,4,5,3,0]),
(1115,#v[1,6,2,4,3,5,0]),
(1115,#v[6,1,4,2,5,3,0]),
(1115,#v[6,1,4,2,3,5,0]),
(1115,#v[6,1,2,3,4,5,0]),
(1115,#v[6,1,4,5,2,3,0]),
(1115,#v[6,1,2,4,5,3,0]),
(1115,#v[6,1,2,4,3,5,0]),
(1115,#v[6,4,5,1,2,3,0]),
(1115,#v[6,4,1,2,5,3,0]),
(1115,#v[6,4,1,2,3,5,0]),
(1115,#v[6,4,1,5,2,3,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 249) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 249 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent249
