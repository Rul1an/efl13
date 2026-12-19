module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent226
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,3),(7,12),(8,21),(9,26),(10,38),(11,41),(12,48)]
private theorem fromParent : baseCells (EFL66.models 226) = concreteCells := by decide +kernel
private def links : List Link := [
(171,#v[6,4,0,1,2,3,5]),
(32,#v[6,4,0,1,2,3,5]),
(32,#v[0,1,6,4,2,3,5]),
(34,#v[4,6,0,1,3,2,5]),
(34,#v[6,4,1,0,3,2,5]),
(34,#v[6,4,0,1,2,3,5]),
(34,#v[4,6,1,0,2,3,5]),
(32,#v[0,1,2,3,6,4,5]),
(3,#v[6,4,2,3,0,1,5]),
(3,#v[6,4,0,1,2,3,5]),
(3,#v[0,1,6,4,2,3,5]),
(0,#v[6,0,2,5,3,4,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 226) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 226 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent226
