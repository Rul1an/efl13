module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent179
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,22),(1,44),(2,16),(3,0),(4,49),(5,0),(6,10),(7,5),(8,0),(9,32),(10,8),(11,0),(12,3)]
private theorem fromParent : baseCells (EFL66.models 179) = concreteCells := by decide +kernel
private def links : List Link := [
(401,#v[0,1,2,4,3,6,5]),
(76,#v[0,1,2,4,3,6,5]),
(87,#v[0,1,2,4,3,6,5]),
(27,#v[4,3,6,0,5,2,1]),
(77,#v[0,1,2,4,6,3,5]),
(31,#v[1,6,0,5,2,4,3]),
(402,#v[0,1,2,4,6,3,5]),
(166,#v[1,2,0,4,6,3,5]),
(399,#v[0,1,2,4,6,3,5]),
(81,#v[0,2,1,4,6,3,5]),
(160,#v[1,0,6,3,2,5,4]),
(126,#v[0,1,2,4,6,3,5]),
(149,#v[1,0,2,3,6,4,5]),
(165,#v[1,6,0,5,2,4,3]),
(30,#v[0,1,6,4,3,5,2]),
(22,#v[0,2,1,5,6,3,4]),
(13,#v[6,5,3,4,2,1,0]),
(15,#v[2,0,6,1,3,5,4]),
(26,#v[5,3,6,0,4,2,1]),
(11,#v[6,3,5,4,1,2,0]),
(36,#v[6,1,5,2,3,4,0]),
(528,#v[2,0,1,3,6,4,5]),
(82,#v[0,1,2,5,6,4,3]),
(192,#v[2,0,1,3,6,5,4]),
(408,#v[0,2,1,4,6,3,5]),
(229,#v[2,0,6,1,3,4,5]),
(926,#v[0,1,2,4,6,3,5]),
(455,#v[0,1,2,4,6,3,5]),
(475,#v[1,0,2,3,6,4,5]),
(488,#v[1,2,0,4,6,3,5]),
(53,#v[0,1,6,4,3,5,2]),
(127,#v[0,2,1,5,6,3,4]),
(43,#v[2,0,6,1,3,4,5]),
(75,#v[2,0,6,1,3,5,4]),
(134,#v[0,1,2,4,6,3,5]),
(173,#v[0,3,1,5,6,2,4]),
(44,#v[6,1,5,0,4,3,2]),
(39,#v[0,2,6,5,4,3,1]),
(28,#v[4,3,6,0,5,2,1]),
(24,#v[6,2,5,1,4,3,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 179) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 179 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent179
