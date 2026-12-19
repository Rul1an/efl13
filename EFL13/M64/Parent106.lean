module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent106
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,18),(1,28),(2,8),(3,9),(4,3),(5,5),(6,0),(7,16),(8,0),(9,38),(10,32),(11,32),(12,0)]
private theorem fromParent : baseCells (EFL66.models 106) = concreteCells := by decide +kernel
private def links : List Link := [
(148,#v[0,3,6,1,4,5,2]),
(427,#v[0,3,2,1,6,5,4]),
(158,#v[1,4,2,0,6,5,3]),
(407,#v[0,1,2,4,5,6,3]),
(88,#v[0,2,1,3,5,6,4]),
(229,#v[0,2,6,1,4,5,3]),
(160,#v[0,1,6,3,5,4,2]),
(783,#v[0,3,1,2,6,5,4]),
(281,#v[0,3,1,2,6,5,4]),
(580,#v[0,1,2,3,4,5,6]),
(161,#v[0,6,1,3,5,4,2]),
(912,#v[0,1,2,3,4,6,5]),
(373,#v[0,1,2,3,4,6,5]),
(298,#v[0,6,3,1,5,4,2]),
(201,#v[0,6,3,2,4,5,1]),
(191,#v[0,6,3,2,5,4,1]),
(301,#v[0,3,6,1,4,5,2]),
(119,#v[2,4,6,0,3,5,1]),
(141,#v[0,3,6,1,4,5,2]),
(504,#v[4,3,6,1,0,5,2]),
(937,#v[0,1,2,3,4,6,5]),
(428,#v[0,3,2,1,6,5,4]),
(426,#v[0,1,2,3,4,6,5]),
(197,#v[4,3,6,1,0,5,2]),
(140,#v[5,3,6,2,0,4,1]),
(575,#v[2,0,1,5,3,6,4]),
(1015,#v[2,0,1,4,3,6,5]),
(401,#v[0,1,2,6,4,5,3]),
(529,#v[2,0,1,4,3,6,5]),
(130,#v[0,1,2,6,4,5,3]),
(208,#v[2,0,1,5,3,6,4]),
(292,#v[6,1,3,4,0,5,2]),
(797,#v[0,3,1,2,6,5,4]),
(260,#v[0,5,1,2,6,4,3]),
(178,#v[6,1,4,5,2,3,0]),
(266,#v[0,1,6,2,4,5,3]),
(714,#v[0,1,6,2,4,5,3]),
(253,#v[0,1,6,2,4,5,3]),
(84,#v[2,0,6,5,1,3,4]),
(952,#v[1,0,2,4,3,6,5]),
(275,#v[0,3,1,2,6,4,5]),
(469,#v[1,0,2,4,3,6,5]),
(784,#v[0,3,1,2,6,4,5]),
(908,#v[0,1,2,3,4,6,5]),
(1371,#v[0,1,2,3,4,6,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 106) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 106 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent106
