module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent137
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,16),(1,22),(2,0),(3,10),(4,0),(5,3),(6,32),(7,16),(8,12),(9,32),(10,0),(11,5),(12,41)]
private theorem fromParent : baseCells (EFL66.models 137) = concreteCells := by decide +kernel
private def links : List Link := [
(462,#v[1,2,0,3,6,4,5]),
(1021,#v[2,0,1,3,6,4,5]),
(462,#v[3,2,0,1,6,4,5]),
(554,#v[2,0,1,3,6,4,5]),
(462,#v[1,0,2,3,6,4,5]),
(462,#v[3,0,2,1,6,4,5]),
(542,#v[2,0,1,3,6,4,5]),
(147,#v[1,2,0,3,6,4,5]),
(167,#v[1,0,3,2,5,4,6]),
(147,#v[3,2,0,1,6,4,5]),
(167,#v[2,0,3,1,5,4,6]),
(147,#v[1,0,2,3,6,4,5]),
(147,#v[3,0,2,1,6,4,5]),
(1026,#v[0,2,3,1,4,6,5]),
(542,#v[0,2,3,1,4,6,5]),
(439,#v[0,1,2,3,4,5,6]),
(949,#v[1,2,0,3,6,4,5]),
(462,#v[0,3,1,2,4,6,5]),
(489,#v[0,1,2,3,4,5,6]),
(949,#v[3,2,0,1,6,4,5]),
(1021,#v[0,2,3,1,4,6,5]),
(949,#v[1,0,2,3,6,4,5]),
(1417,#v[2,0,1,3,6,4,5]),
(949,#v[3,0,2,1,6,4,5]),
(1026,#v[2,0,1,3,6,4,5]),
(462,#v[2,3,1,0,4,6,5]),
(489,#v[0,2,1,3,4,5,6]),
(462,#v[0,1,3,2,4,6,5]),
(462,#v[2,1,3,0,4,6,5]),
(167,#v[0,1,2,3,4,5,6]),
(167,#v[0,2,1,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 137) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 137 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent137
