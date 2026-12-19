module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent014
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,16),(2,0),(3,0),(4,9),(5,0),(6,6),(7,5),(8,60),(9,32),(10,32),(11,16),(12,3)]
private theorem fromParent : baseCells (EFL66.models 14) = concreteCells := by decide +kernel
private def links : List Link := [
(331,#v[0,1,2,3,5,4,6]),
(112,#v[0,1,3,2,5,4,6]),
(57,#v[0,1,2,3,4,5,6]),
(878,#v[0,1,2,3,4,5,6]),
(444,#v[0,1,3,2,4,5,6]),
(331,#v[0,1,2,3,4,5,6]),
(112,#v[0,1,3,2,4,5,6]),
(863,#v[0,1,2,3,6,4,5]),
(331,#v[1,0,2,3,5,4,6]),
(331,#v[0,1,3,2,5,4,6]),
(331,#v[1,0,3,2,5,4,6]),
(325,#v[0,1,2,3,6,4,5]),
(542,#v[0,1,2,3,5,4,6]),
(112,#v[0,1,2,3,5,4,6]),
(57,#v[1,0,2,3,4,5,6]),
(57,#v[0,1,3,2,4,5,6]),
(57,#v[1,0,3,2,4,5,6]),
(183,#v[0,1,2,3,4,5,6]),
(878,#v[1,0,2,3,4,5,6]),
(1349,#v[0,1,2,3,6,4,5]),
(878,#v[0,1,3,2,4,5,6]),
(878,#v[1,0,3,2,4,5,6]),
(860,#v[0,1,2,3,6,4,5]),
(863,#v[0,1,2,3,4,6,5]),
(1026,#v[0,1,2,3,4,5,6]),
(444,#v[0,1,2,3,4,5,6]),
(331,#v[1,0,2,3,4,5,6]),
(331,#v[0,1,3,2,4,5,6]),
(331,#v[1,0,3,2,4,5,6]),
(536,#v[0,1,2,3,4,5,6]),
(542,#v[0,1,2,3,4,5,6]),
(112,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 14) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 14 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent014
