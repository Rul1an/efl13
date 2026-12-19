module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent149
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,20),(1,25),(2,5),(3,0),(4,38),(5,32),(6,10),(7,16),(8,3),(9,0),(10,8),(11,32),(12,0)]
private theorem fromParent : baseCells (EFL66.models 149) = concreteCells := by decide +kernel
private def links : List Link := [
(306,#v[0,1,3,2,6,5,4]),
(407,#v[0,1,2,3,4,6,5]),
(488,#v[0,2,1,4,3,5,6]),
(818,#v[0,1,3,2,6,5,4]),
(573,#v[0,2,3,1,6,5,4]),
(80,#v[0,1,2,3,4,6,5]),
(165,#v[0,6,1,5,4,3,2]),
(207,#v[1,2,4,0,6,5,3]),
(89,#v[6,2,4,0,3,5,1]),
(391,#v[0,1,2,3,4,5,6]),
(526,#v[2,0,1,3,4,6,5]),
(1012,#v[2,0,1,3,4,6,5]),
(260,#v[1,0,5,2,6,3,4]),
(488,#v[0,1,2,3,4,5,6]),
(271,#v[6,4,1,3,0,5,2]),
(797,#v[1,0,3,2,6,4,5]),
(535,#v[1,2,4,0,6,5,3]),
(165,#v[0,1,6,4,5,3,2]),
(79,#v[6,5,2,3,0,4,1]),
(194,#v[1,2,5,0,6,4,3]),
(89,#v[6,4,2,3,0,5,1]),
(121,#v[6,4,3,2,1,5,0]),
(534,#v[1,4,2,6,0,5,3]),
(819,#v[0,3,1,6,2,4,5]),
(534,#v[1,2,4,0,6,5,3]),
(306,#v[0,3,1,6,2,5,4]),
(570,#v[2,1,0,4,3,6,5]),
(260,#v[1,5,0,6,2,3,4]),
(1006,#v[2,0,1,3,4,6,5]),
(570,#v[2,0,1,3,4,6,5]),
(573,#v[0,3,2,6,1,5,4]),
(818,#v[0,3,1,6,2,5,4]),
(535,#v[1,4,2,6,0,5,3]),
(1038,#v[2,1,0,4,3,6,5]),
(578,#v[2,0,1,3,4,6,5]),
(797,#v[1,3,0,6,2,4,5]),
(271,#v[6,1,4,0,3,5,2]),
(1038,#v[2,0,1,3,4,6,5]),
(1413,#v[2,0,1,3,4,6,5]),
(205,#v[6,3,4,0,1,5,2]),
(207,#v[1,4,2,6,0,5,3]),
(194,#v[1,5,2,6,0,4,3]),
(204,#v[2,0,1,3,4,6,5]),
(79,#v[6,2,5,0,3,4,1]),
(121,#v[6,3,4,1,2,5,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 149) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 149 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent149
