module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent172
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,25),(1,32),(2,16),(3,32),(4,22),(5,44),(6,0),(7,0),(8,10),(9,0),(10,0),(11,5),(12,3)]
private theorem fromParent : baseCells (EFL66.models 172) = concreteCells := by decide +kernel
private def links : List Link := [
(151,#v[1,0,2,3,6,5,4]),
(463,#v[1,0,2,3,6,5,4]),
(118,#v[0,1,2,3,6,4,5]),
(13,#v[0,2,1,3,6,4,5]),
(13,#v[2,0,3,1,6,4,5]),
(29,#v[6,2,5,4,1,3,0]),
(151,#v[0,1,3,2,6,5,4]),
(449,#v[0,1,2,3,6,4,5]),
(128,#v[0,1,2,3,6,5,4]),
(128,#v[1,0,3,2,6,5,4]),
(170,#v[0,3,1,2,6,4,5]),
(35,#v[1,3,6,4,5,2,0]),
(112,#v[0,1,2,3,6,4,5]),
(34,#v[6,1,4,0,2,5,3]),
(443,#v[0,1,2,3,6,4,5]),
(123,#v[0,2,1,3,6,4,5]),
(123,#v[2,0,3,1,6,4,5]),
(167,#v[0,3,1,2,6,4,5]),
(32,#v[0,1,6,4,3,5,2]),
(463,#v[0,1,3,2,6,5,4]),
(444,#v[0,1,2,3,6,4,5]),
(169,#v[1,2,0,3,6,5,4]),
(452,#v[0,1,2,3,6,5,4]),
(943,#v[0,1,2,3,6,4,5]),
(452,#v[1,0,3,2,6,5,4]),
(489,#v[0,3,1,2,6,4,5]),
(174,#v[0,1,3,2,6,5,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 172) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 172 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent172
