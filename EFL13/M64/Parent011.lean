module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent011
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,28),(2,0),(3,0),(4,6),(5,32),(6,16),(7,9),(8,3),(9,5),(10,0),(11,48),(12,32)]
private theorem fromParent : baseCells (EFL66.models 11) = concreteCells := by decide +kernel
private def links : List Link := [
(876,#v[0,2,1,3,6,5,4]),
(347,#v[0,2,1,3,6,5,4]),
(346,#v[0,2,1,3,6,5,4]),
(449,#v[0,1,3,2,4,5,6]),
(345,#v[0,2,1,3,6,5,4]),
(67,#v[0,2,1,3,6,5,4]),
(118,#v[0,1,3,2,4,5,6]),
(122,#v[0,1,3,2,4,5,6]),
(117,#v[0,1,3,2,4,5,6]),
(863,#v[0,1,2,3,6,5,4]),
(325,#v[0,1,2,3,6,5,4]),
(555,#v[0,1,2,3,4,5,6]),
(181,#v[0,1,2,3,4,5,6]),
(876,#v[0,2,3,1,6,5,4]),
(867,#v[0,1,2,3,6,5,4]),
(865,#v[0,1,2,3,6,4,5]),
(876,#v[2,0,1,3,6,5,4]),
(1021,#v[2,3,0,1,6,5,4]),
(876,#v[2,0,3,1,6,5,4]),
(1345,#v[0,1,2,3,6,5,4]),
(861,#v[0,1,2,3,6,4,5]),
(347,#v[0,2,3,1,6,5,4]),
(346,#v[0,2,3,1,6,5,4]),
(449,#v[0,1,2,3,4,5,6]),
(345,#v[0,2,3,1,6,5,4]),
(326,#v[0,1,2,3,6,4,5]),
(347,#v[2,0,1,3,6,5,4]),
(554,#v[2,3,0,1,6,5,4]),
(347,#v[2,0,3,1,6,5,4]),
(346,#v[2,0,1,3,6,5,4]),
(553,#v[2,3,0,1,6,5,4]),
(346,#v[2,0,3,1,6,5,4]),
(345,#v[2,0,1,3,6,5,4]),
(552,#v[2,3,0,1,6,5,4]),
(345,#v[2,0,3,1,6,5,4]),
(67,#v[0,2,3,1,6,5,4]),
(118,#v[0,1,2,3,4,5,6]),
(122,#v[0,1,2,3,4,5,6]),
(117,#v[0,1,2,3,4,5,6]),
(67,#v[2,0,1,3,6,5,4]),
(188,#v[2,3,0,1,6,5,4]),
(67,#v[2,0,3,1,6,5,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 11) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 11 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent011
