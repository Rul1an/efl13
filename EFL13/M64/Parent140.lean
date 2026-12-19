module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent140
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,12),(1,22),(2,3),(3,32),(4,8),(5,0),(6,0),(7,5),(8,10),(9,32),(10,49),(11,0),(12,16)]
private theorem fromParent : baseCells (EFL66.models 140) = concreteCells := by decide +kernel
private def links : List Link := [
(165,#v[0,2,1,3,4,5,6]),
(486,#v[0,2,1,3,4,5,6]),
(167,#v[1,6,0,5,2,4,3]),
(405,#v[0,1,2,4,6,3,5]),
(79,#v[0,1,2,4,6,3,5]),
(946,#v[1,0,2,3,6,4,5]),
(528,#v[2,0,1,3,6,5,4]),
(456,#v[1,0,2,3,6,4,5]),
(98,#v[4,1,2,0,6,5,3]),
(396,#v[0,1,2,4,6,3,5]),
(378,#v[4,1,2,0,6,5,3]),
(895,#v[0,1,2,4,6,3,5]),
(107,#v[4,2,1,0,6,5,3]),
(503,#v[3,1,0,2,6,4,5]),
(50,#v[6,3,5,4,1,2,0]),
(468,#v[3,2,0,1,6,5,4]),
(156,#v[6,2,4,1,3,5,0]),
(978,#v[3,1,0,2,6,4,5]),
(498,#v[3,1,0,2,6,4,5]),
(548,#v[3,0,1,2,6,5,4]),
(107,#v[4,1,2,0,6,5,3]),
(184,#v[2,0,1,3,6,4,5]),
(998,#v[2,0,1,3,6,4,5]),
(503,#v[3,0,1,2,6,4,5]),
(405,#v[0,2,1,4,6,3,5]),
(512,#v[2,0,1,3,6,4,5]),
(165,#v[0,1,2,3,4,5,6]),
(50,#v[6,5,3,4,1,2,0]),
(79,#v[0,2,1,4,6,3,5]),
(1018,#v[3,0,1,2,6,5,4]),
(468,#v[3,0,2,1,6,5,4]),
(543,#v[3,0,1,2,6,5,4]),
(540,#v[2,0,1,3,6,4,5]),
(156,#v[6,4,2,1,3,5,0]),
(978,#v[3,0,1,2,6,4,5]),
(946,#v[1,2,0,3,6,4,5]),
(992,#v[2,0,1,3,6,4,5]),
(1405,#v[2,0,1,3,6,4,5]),
(993,#v[2,0,1,3,6,4,5]),
(486,#v[0,1,2,3,4,5,6]),
(498,#v[3,0,1,2,6,4,5]),
(528,#v[2,1,0,3,6,5,4]),
(456,#v[1,2,0,3,6,4,5]),
(167,#v[1,0,6,5,2,4,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 140) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 140 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent140
