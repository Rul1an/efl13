module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent010
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,16),(2,9),(3,6),(4,28),(5,32),(6,3),(7,0),(8,0),(9,16),(10,5),(11,32),(12,32)]
private theorem fromParent : baseCells (EFL66.models 10) = concreteCells := by decide +kernel
private def links : List Link := [
(346,#v[0,1,2,3,4,5,6]),
(887,#v[0,2,1,3,6,5,4]),
(448,#v[0,1,3,2,4,5,6]),
(876,#v[0,1,2,3,4,5,6]),
(443,#v[0,1,3,2,4,5,6]),
(1355,#v[0,2,1,3,6,5,4]),
(943,#v[0,1,3,2,4,5,6]),
(448,#v[0,1,2,3,4,5,6]),
(346,#v[1,0,2,3,4,5,6]),
(887,#v[2,0,1,3,6,5,4]),
(346,#v[0,1,3,2,4,5,6]),
(887,#v[0,2,3,1,6,5,4]),
(553,#v[0,1,2,3,4,5,6]),
(867,#v[0,1,2,3,6,4,5]),
(346,#v[1,0,3,2,4,5,6]),
(1033,#v[2,3,0,1,6,5,4]),
(1345,#v[0,1,2,3,6,4,5]),
(887,#v[2,0,3,1,6,5,4]),
(443,#v[0,1,2,3,4,5,6]),
(943,#v[0,1,2,3,4,5,6]),
(876,#v[1,0,2,3,4,5,6]),
(1355,#v[2,0,1,3,6,5,4]),
(876,#v[0,1,3,2,4,5,6]),
(1355,#v[0,2,3,1,6,5,4]),
(539,#v[0,1,2,3,4,5,6]),
(863,#v[0,1,2,3,4,5,6]),
(1022,#v[0,1,2,3,4,5,6]),
(1349,#v[0,1,2,3,6,5,4]),
(1021,#v[0,1,2,3,4,5,6]),
(1351,#v[0,1,2,3,6,4,5]),
(876,#v[1,0,3,2,4,5,6]),
(1417,#v[2,3,0,1,6,5,4]),
(1355,#v[2,0,3,1,6,5,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 10) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 10 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent010
