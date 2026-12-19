module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent068
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,20),(1,40),(2,0),(3,0),(4,32),(5,9),(6,0),(7,48),(8,3),(9,14),(10,18),(11,5),(12,0)]
private theorem fromParent : baseCells (EFL66.models 68) = concreteCells := by decide +kernel
private def links : List Link := [
(193,#v[2,0,6,1,3,4,5]),
(13,#v[0,6,2,1,5,4,3]),
(566,#v[2,0,6,1,3,4,5]),
(47,#v[5,4,6,3,1,0,2]),
(149,#v[1,0,2,6,3,5,4]),
(137,#v[1,6,2,0,5,3,4]),
(26,#v[5,3,6,4,0,1,2]),
(9,#v[5,4,6,3,1,0,2]),
(544,#v[3,0,1,6,2,4,5]),
(74,#v[4,2,1,6,0,3,5]),
(193,#v[2,6,0,1,3,4,5]),
(74,#v[4,1,2,6,0,3,5]),
(13,#v[0,2,6,1,5,4,3]),
(562,#v[3,0,1,6,2,4,5]),
(540,#v[2,0,1,6,3,5,4]),
(1029,#v[3,0,1,6,2,4,5]),
(541,#v[3,0,1,6,2,5,4]),
(531,#v[2,6,1,0,4,3,5]),
(438,#v[0,1,2,3,4,5,6]),
(566,#v[2,6,0,1,3,4,5]),
(531,#v[2,1,6,0,4,3,5]),
(184,#v[2,0,1,6,3,5,4]),
(144,#v[1,6,2,0,5,3,4]),
(102,#v[0,1,2,3,4,5,6]),
(47,#v[5,6,4,3,1,0,2]),
(144,#v[1,2,6,0,5,3,4]),
(182,#v[2,0,1,6,3,5,4]),
(149,#v[1,2,0,6,3,5,4]),
(78,#v[0,6,2,1,5,4,3]),
(98,#v[0,1,2,3,4,5,6]),
(78,#v[0,2,6,1,5,4,3]),
(137,#v[1,2,6,0,5,3,4]),
(26,#v[5,6,3,4,0,1,2]),
(9,#v[5,6,4,3,1,0,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 68) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 68 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent068
