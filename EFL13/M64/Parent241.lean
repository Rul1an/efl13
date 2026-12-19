module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent241
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,2),(1,4),(2,32),(3,4),(4,2),(5,13),(6,8),(7,32),(8,3),(9,16),(10,16),(11,49),(12,8)]
private theorem fromParent : baseCells (EFL66.models 241) = concreteCells := by decide +kernel
private def links : List Link := [
(1146,#v[4,1,2,6,5,3,0]),
(1120,#v[6,3,1,2,4,5,0]),
(1146,#v[4,1,2,6,3,5,0]),
(1078,#v[2,0,3,6,4,5,1]),
(1078,#v[2,0,4,5,6,3,1]),
(1146,#v[4,1,6,2,5,3,0]),
(1120,#v[6,3,4,5,1,2,0]),
(1078,#v[2,0,4,5,3,6,1]),
(1146,#v[4,1,6,2,3,5,0]),
(1078,#v[2,0,6,3,4,5,1]),
(1121,#v[6,5,1,2,4,3,0]),
(1102,#v[6,3,1,4,5,2,0]),
(1121,#v[6,5,3,4,1,2,0]),
(1100,#v[6,3,1,2,4,5,0]),
(1121,#v[6,5,1,2,3,4,0]),
(1101,#v[6,5,1,2,3,4,0]),
(1102,#v[6,3,1,4,2,5,0]),
(1101,#v[6,5,3,4,1,2,0]),
(1102,#v[6,3,4,1,5,2,0]),
(1121,#v[6,5,4,3,1,2,0]),
(1100,#v[6,3,4,5,1,2,0]),
(1102,#v[6,3,4,1,2,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 241) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 241 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent241
