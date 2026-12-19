module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent141
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,22),(1,32),(2,10),(3,0),(4,3),(5,0),(6,32),(7,12),(8,0),(9,0),(10,5),(11,57),(12,16)]
private theorem fromParent : baseCells (EFL66.models 141) = concreteCells := by decide +kernel
private def links : List Link := [
(111,#v[0,1,2,3,6,5,4]),
(439,#v[0,1,2,3,6,5,4]),
(151,#v[1,2,0,3,6,4,5]),
(31,#v[0,1,2,3,4,5,6]),
(25,#v[1,2,0,3,6,4,5]),
(151,#v[3,2,0,1,6,4,5]),
(555,#v[2,0,1,3,6,4,5]),
(151,#v[1,0,2,3,6,4,5]),
(151,#v[3,0,2,1,6,4,5]),
(181,#v[2,0,1,3,6,4,5]),
(31,#v[0,2,1,3,4,5,6]),
(25,#v[3,2,0,1,6,4,5]),
(25,#v[1,0,2,3,6,4,5]),
(25,#v[3,0,2,1,6,4,5]),
(463,#v[1,2,0,3,6,4,5]),
(169,#v[0,1,2,3,4,5,6]),
(138,#v[1,2,0,3,6,4,5]),
(34,#v[4,6,1,0,3,5,2]),
(463,#v[3,2,0,1,6,4,5]),
(169,#v[0,2,1,3,4,5,6]),
(138,#v[3,2,0,1,6,4,5]),
(463,#v[1,0,2,3,6,4,5]),
(1022,#v[2,0,1,3,6,4,5]),
(463,#v[3,0,2,1,6,4,5]),
(536,#v[2,0,1,3,6,4,5]),
(539,#v[2,0,1,3,6,4,5]),
(138,#v[1,0,2,3,6,4,5]),
(138,#v[3,0,2,1,6,4,5]),
(34,#v[0,6,1,4,3,5,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 141) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 141 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent141
