module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent158
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,16),(1,20),(2,32),(3,0),(4,3),(5,10),(6,38),(7,16),(8,8),(9,0),(10,5),(11,41),(12,0)]
private theorem fromParent : baseCells (EFL66.models 158) = concreteCells := by decide +kernel
private def links : List Link := [
(393,#v[0,1,2,3,4,6,5]),
(162,#v[1,6,0,5,3,2,4]),
(137,#v[1,2,0,4,3,6,5]),
(116,#v[0,1,2,3,4,6,5]),
(50,#v[1,0,3,2,4,6,5]),
(483,#v[1,2,0,4,3,6,5]),
(461,#v[1,2,0,4,3,6,5]),
(304,#v[0,1,3,2,4,6,5]),
(447,#v[0,1,2,3,4,6,5]),
(923,#v[0,1,2,3,4,6,5]),
(291,#v[1,0,3,2,4,6,5]),
(521,#v[2,1,0,4,3,6,5]),
(137,#v[6,2,5,1,3,4,0]),
(175,#v[6,5,0,4,2,3,1]),
(206,#v[0,2,3,1,5,6,4]),
(134,#v[2,0,3,1,5,6,4]),
(390,#v[0,1,2,3,4,6,5]),
(167,#v[0,6,1,5,4,3,2]),
(89,#v[0,1,2,3,5,6,4]),
(121,#v[1,0,3,2,5,6,4]),
(486,#v[1,2,0,3,5,6,4]),
(408,#v[0,1,2,3,5,6,4]),
(446,#v[1,0,3,2,5,6,4]),
(921,#v[0,1,2,3,4,6,5]),
(460,#v[1,0,2,3,5,6,4]),
(89,#v[6,1,4,0,5,3,2]),
(478,#v[1,6,0,5,3,2,4]),
(395,#v[0,2,1,3,4,6,5]),
(442,#v[0,1,2,3,4,6,5]),
(920,#v[0,1,2,3,4,6,5]),
(286,#v[1,0,3,2,4,6,5]),
(122,#v[6,2,4,0,5,3,1]),
(168,#v[0,1,6,4,5,3,2]),
(133,#v[6,4,3,1,5,2,0]),
(273,#v[6,1,4,0,5,3,2]),
(953,#v[1,2,0,4,3,6,5]),
(924,#v[0,2,1,3,4,6,5]),
(487,#v[1,0,2,3,4,6,5]),
(571,#v[0,2,3,1,5,6,4]),
(816,#v[0,1,3,2,4,6,5]),
(942,#v[0,1,2,3,4,6,5]),
(455,#v[2,0,3,1,5,6,4]),
(796,#v[1,0,3,2,4,6,5]),
(1000,#v[2,0,1,3,4,6,5]),
(1372,#v[0,1,2,3,4,6,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 158) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 158 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent158
