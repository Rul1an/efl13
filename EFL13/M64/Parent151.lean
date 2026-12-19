module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent151
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,40),(1,48),(2,5),(3,0),(4,3),(5,0),(6,25),(7,38),(8,0),(9,0),(10,20),(11,0),(12,10)]
private theorem fromParent : baseCells (EFL66.models 151) = concreteCells := by decide +kernel
private def links : List Link := [
(23,#v[3,6,1,4,0,2,5]),
(24,#v[3,6,0,5,1,2,4]),
(201,#v[1,4,2,6,0,3,5]),
(24,#v[0,1,3,2,6,5,4]),
(2,#v[0,2,1,4,3,5,6]),
(24,#v[3,0,6,1,5,2,4]),
(2,#v[0,1,2,3,4,5,6]),
(23,#v[3,1,6,0,4,2,5]),
(201,#v[1,2,4,0,6,3,5]),
(24,#v[0,3,1,6,2,5,4]),
(201,#v[6,4,3,1,0,2,5]),
(24,#v[6,5,3,2,0,1,4]),
(201,#v[6,3,4,0,1,2,5]),
(24,#v[6,3,5,0,2,1,4]),
(205,#v[3,6,0,4,2,1,5]),
(205,#v[6,3,4,0,1,2,5]),
(577,#v[6,3,4,0,1,2,5]),
(201,#v[4,1,6,2,3,0,5]),
(201,#v[4,6,1,3,2,0,5]),
(10,#v[0,1,2,3,4,5,6]),
(23,#v[6,3,4,1,2,0,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 151) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 151 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent151
