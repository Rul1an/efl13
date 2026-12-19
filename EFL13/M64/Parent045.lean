module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent045
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,16),(1,26),(2,44),(3,0),(4,32),(5,6),(6,32),(7,16),(8,9),(9,3),(10,5),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 45) = concreteCells := by decide +kernel
private def links : List Link := [
(331,#v[0,1,2,3,6,4,5]),
(138,#v[0,2,1,3,5,4,6]),
(347,#v[0,1,2,3,6,4,5]),
(417,#v[0,2,3,1,6,4,5]),
(317,#v[0,1,2,6,4,5,3]),
(462,#v[0,2,1,3,5,4,6]),
(474,#v[1,0,3,2,6,5,4]),
(876,#v[0,1,2,3,6,4,5]),
(96,#v[0,1,2,3,4,5,6]),
(68,#v[0,1,2,6,4,5,3]),
(146,#v[0,2,1,3,5,4,6]),
(146,#v[0,1,2,3,4,5,6]),
(123,#v[0,2,1,3,5,4,6]),
(331,#v[0,2,1,3,4,6,5]),
(463,#v[0,1,2,3,4,5,6]),
(878,#v[0,2,1,3,4,6,5]),
(138,#v[0,1,2,3,4,5,6]),
(463,#v[0,2,1,3,5,4,6]),
(878,#v[0,1,2,3,6,4,5]),
(417,#v[0,3,2,1,4,6,5]),
(317,#v[0,2,1,6,5,4,3]),
(474,#v[1,3,0,2,5,6,4]),
(462,#v[0,1,2,3,4,5,6]),
(876,#v[0,2,1,3,4,6,5]),
(452,#v[0,1,2,3,4,5,6]),
(931,#v[0,1,3,2,6,5,4]),
(830,#v[0,1,2,6,4,5,3]),
(949,#v[1,3,0,2,5,6,4]),
(949,#v[1,0,3,2,6,5,4]),
(1355,#v[0,1,2,3,6,4,5]),
(123,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 45) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 45 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent045
