module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent136
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,25),(1,32),(2,0),(3,22),(4,0),(5,5),(6,10),(7,12),(8,48),(9,3),(10,0),(11,32),(12,0)]
private theorem fromParent : baseCells (EFL66.models 136) = concreteCells := by decide +kernel
private def links : List Link := [
(181,#v[2,0,1,3,6,5,4]),
(539,#v[2,0,1,3,6,5,4]),
(181,#v[0,2,3,1,6,5,4]),
(441,#v[0,1,2,3,6,5,4]),
(118,#v[2,0,3,1,6,5,4]),
(118,#v[0,2,1,3,6,5,4]),
(118,#v[0,1,2,3,6,5,4]),
(118,#v[2,3,0,1,6,5,4]),
(33,#v[0,1,3,2,6,5,4]),
(33,#v[0,3,1,2,6,5,4]),
(539,#v[0,2,3,1,6,5,4]),
(443,#v[2,0,3,1,6,5,4]),
(443,#v[0,2,1,3,6,5,4]),
(443,#v[0,1,2,3,6,5,4]),
(440,#v[0,1,2,3,6,4,5]),
(443,#v[2,3,0,1,6,5,4]),
(940,#v[0,1,2,3,6,5,4]),
(168,#v[0,1,3,2,6,5,4]),
(117,#v[2,0,3,1,6,5,4]),
(117,#v[0,2,1,3,6,5,4]),
(117,#v[0,1,2,3,6,5,4]),
(168,#v[0,3,1,2,6,5,4]),
(117,#v[2,3,0,1,6,5,4]),
(32,#v[0,1,3,2,6,5,4]),
(32,#v[0,3,1,2,6,5,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 136) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 136 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent136
