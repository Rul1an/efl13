module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent046
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,26),(1,44),(2,0),(3,16),(4,6),(5,0),(6,48),(7,9),(8,3),(9,5),(10,32),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 46) = concreteCells := by decide +kernel
private def links : List Link := [
(331,#v[0,2,1,3,5,6,4]),
(151,#v[0,1,2,3,4,5,6]),
(57,#v[0,2,1,3,4,6,5]),
(25,#v[0,1,2,3,4,5,6]),
(57,#v[0,1,2,3,6,4,5]),
(331,#v[0,1,2,3,6,5,4]),
(151,#v[0,2,1,3,5,4,6]),
(25,#v[0,2,1,3,5,4,6]),
(96,#v[0,1,3,2,6,5,4]),
(346,#v[0,1,2,3,6,4,5]),
(68,#v[1,0,2,6,3,5,4]),
(147,#v[1,3,0,2,5,6,4]),
(146,#v[1,0,3,2,6,5,4]),
(67,#v[0,1,2,3,6,4,5]),
(417,#v[0,1,3,2,6,5,4]),
(95,#v[0,1,3,2,6,5,4]),
(128,#v[0,1,2,3,4,5,6]),
(96,#v[0,3,1,2,5,6,4]),
(345,#v[0,1,2,3,6,4,5]),
(317,#v[2,0,1,6,3,4,5]),
(462,#v[1,3,0,2,5,6,4]),
(462,#v[1,0,3,2,6,5,4]),
(346,#v[0,2,1,3,4,6,5]),
(887,#v[0,1,2,3,6,4,5]),
(54,#v[0,1,2,6,4,5,3]),
(145,#v[1,3,0,2,5,6,4]),
(145,#v[1,0,3,2,6,5,4]),
(68,#v[1,2,0,6,5,3,4]),
(146,#v[1,3,0,2,5,6,4]),
(147,#v[1,0,3,2,6,5,4]),
(13,#v[0,2,1,3,5,4,6]),
(6,#v[5,6,4,3,0,2,1]),
(4,#v[0,1,2,6,4,5,3]),
(5,#v[3,6,5,4,1,2,0]),
(5,#v[3,5,6,4,2,1,0]),
(12,#v[0,1,2,3,4,5,6]),
(13,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 46) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 46 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent046
