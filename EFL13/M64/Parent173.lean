module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent173
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,44),(1,48),(2,3),(3,0),(4,0),(5,0),(6,25),(7,32),(8,0),(9,22),(10,0),(11,5),(12,10)]
private theorem fromParent : baseCells (EFL66.models 173) = concreteCells := by decide +kernel
private def links : List Link := [
(31,#v[1,2,0,3,6,5,4]),
(112,#v[0,1,2,3,6,5,4]),
(30,#v[0,3,1,2,6,4,5]),
(117,#v[0,1,2,3,6,4,5]),
(12,#v[1,0,3,2,6,5,4]),
(12,#v[0,1,2,3,6,5,4]),
(3,#v[0,1,6,4,3,5,2]),
(167,#v[1,2,0,3,6,5,4]),
(29,#v[5,4,6,2,1,0,3]),
(448,#v[0,1,2,3,6,4,5]),
(138,#v[1,0,2,3,6,5,4]),
(122,#v[0,1,2,3,6,4,5]),
(138,#v[0,1,3,2,6,5,4]),
(123,#v[1,0,3,2,6,5,4]),
(123,#v[0,1,2,3,6,5,4]),
(25,#v[1,0,2,3,6,5,4]),
(25,#v[0,1,3,2,6,5,4]),
(13,#v[1,0,3,2,6,5,4]),
(13,#v[0,1,2,3,6,5,4]),
(35,#v[3,1,6,4,0,2,5]),
(1,#v[5,4,6,3,1,0,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 173) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 173 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent173
