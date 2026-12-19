module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent248
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,2),(1,4),(2,32),(3,57),(4,4),(5,1),(6,16),(7,7),(8,8),(9,32),(10,2),(11,16),(12,8)]
private theorem fromParent : baseCells (EFL66.models 248) = concreteCells := by decide +kernel
private def links : List Link := [
(1116,#v[6,1,2,4,5,3,0]),
(1097,#v[6,1,2,3,4,5,0]),
(1069,#v[6,0,1,3,4,5,2]),
(1116,#v[6,1,2,4,3,5,0]),
(1116,#v[6,1,2,3,4,5,0]),
(1275,#v[1,2,6,4,5,3,0]),
(1118,#v[6,1,4,5,2,3,0]),
(1118,#v[6,1,4,2,5,3,0]),
(1275,#v[1,2,6,4,3,5,0]),
(1275,#v[1,2,6,3,4,5,0]),
(1118,#v[6,1,4,2,3,5,0]),
(1275,#v[1,6,2,4,5,3,0]),
(1118,#v[6,4,1,5,2,3,0]),
(1118,#v[6,4,1,2,5,3,0]),
(1275,#v[1,6,2,4,3,5,0]),
(1275,#v[1,6,2,3,4,5,0]),
(1118,#v[6,4,1,2,3,5,0]),
(1273,#v[1,4,5,6,2,3,0]),
(1273,#v[1,4,5,2,6,3,0]),
(1099,#v[6,4,5,3,1,2,0]),
(1117,#v[6,4,5,1,2,3,0]),
(1099,#v[6,4,5,1,3,2,0]),
(1273,#v[1,4,5,2,3,6,0]),
(1099,#v[6,4,5,1,2,3,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 248) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 248 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent248
