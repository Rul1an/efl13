module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent060
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,25),(1,42),(2,16),(3,6),(4,52),(5,3),(6,0),(7,8),(8,0),(9,32),(10,5),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 60) = concreteCells := by decide +kernel
private def links : List Link := [
(82,#v[0,1,2,3,4,5,6]),
(7,#v[0,1,2,3,4,5,6]),
(320,#v[2,0,1,3,4,6,5]),
(55,#v[2,0,1,3,4,6,5]),
(55,#v[0,2,1,3,6,4,5]),
(7,#v[1,0,2,3,5,4,6]),
(320,#v[0,2,1,3,6,4,5]),
(82,#v[1,0,2,3,5,4,6]),
(88,#v[0,1,2,3,4,5,6]),
(23,#v[6,3,4,1,2,5,0]),
(22,#v[4,3,6,5,2,1,0]),
(88,#v[2,1,0,5,4,3,6]),
(22,#v[6,3,4,1,2,5,0]),
(23,#v[3,4,6,5,1,2,0]),
(71,#v[0,1,2,6,3,4,5]),
(319,#v[0,2,1,3,6,4,5]),
(71,#v[1,2,0,4,6,3,5]),
(80,#v[1,0,2,3,5,4,6]),
(6,#v[0,1,2,6,3,4,5]),
(22,#v[6,4,3,2,1,5,0]),
(22,#v[3,4,6,5,1,2,0]),
(88,#v[0,2,1,4,3,5,6]),
(407,#v[0,1,2,3,4,5,6]),
(80,#v[0,1,2,3,4,5,6]),
(22,#v[4,6,3,2,5,1,0]),
(82,#v[1,2,0,5,3,4,6]),
(7,#v[1,2,0,5,3,4,6]),
(55,#v[0,1,2,6,3,4,5]),
(320,#v[0,1,2,6,3,4,5]),
(80,#v[1,2,0,5,3,4,6]),
(407,#v[1,2,0,5,3,4,6]),
(88,#v[1,2,0,5,3,4,6]),
(22,#v[3,6,4,1,5,2,0]),
(319,#v[0,1,2,6,3,4,5]),
(71,#v[1,0,2,6,4,3,5]),
(88,#v[2,0,1,4,5,3,6]),
(319,#v[2,0,1,3,4,6,5]),
(407,#v[1,0,2,3,5,4,6]),
(857,#v[0,1,2,6,3,4,5]),
(88,#v[1,0,2,3,5,4,6]),
(23,#v[3,6,4,1,5,2,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 60) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 60 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent060
