module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent039
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,6),(1,16),(2,0),(3,16),(4,42),(5,24),(6,0),(7,5),(8,32),(9,3),(10,4),(11,9),(12,32)]
private theorem fromParent : baseCells (EFL66.models 39) = concreteCells := by decide +kernel
private def links : List Link := [
(948,#v[1,2,4,0,3,6,5]),
(459,#v[1,2,4,0,3,6,5]),
(288,#v[0,1,2,3,4,5,6]),
(783,#v[0,1,2,3,4,5,6]),
(1367,#v[0,2,3,1,4,6,5]),
(902,#v[0,2,3,1,4,6,5]),
(796,#v[0,1,2,3,4,5,6]),
(274,#v[0,1,2,3,4,5,6]),
(286,#v[0,1,2,3,4,5,6]),
(700,#v[0,1,2,3,4,5,6]),
(1364,#v[0,1,3,2,4,6,5]),
(1014,#v[2,1,4,0,3,6,5]),
(899,#v[0,1,3,2,4,6,5]),
(982,#v[0,1,2,3,4,5,6]),
(885,#v[0,1,2,3,5,6,4]),
(691,#v[0,1,2,6,5,4,3]),
(300,#v[0,1,2,3,4,5,6]),
(355,#v[0,2,1,3,5,6,4]),
(527,#v[2,1,4,0,3,6,5]),
(501,#v[0,1,2,3,4,5,6]),
(360,#v[0,1,2,3,5,6,4]),
(241,#v[0,1,2,6,5,4,3]),
(566,#v[0,6,2,3,4,5,1]),
(330,#v[1,2,0,6,5,4,3]),
(1248,#v[0,1,2,3,4,6,5]),
(816,#v[0,1,2,3,4,5,6]),
(881,#v[0,2,1,3,5,6,4]),
(1362,#v[0,1,3,2,4,6,5]),
(818,#v[0,1,2,3,4,5,6]),
(896,#v[0,1,3,2,4,6,5]),
(978,#v[0,1,2,3,4,5,6]),
(884,#v[0,1,2,3,5,6,4]),
(1410,#v[2,0,3,1,4,6,5]),
(1361,#v[0,1,3,2,4,6,5]),
(1396,#v[0,1,2,3,4,5,6]),
(1354,#v[0,1,2,3,5,6,4]),
(1223,#v[0,1,2,6,5,4,3]),
(1002,#v[2,0,3,1,4,6,5]),
(977,#v[0,1,2,3,4,5,6]),
(883,#v[0,1,2,3,5,6,4]),
(693,#v[0,1,2,6,5,4,3]),
(684,#v[0,6,2,3,4,5,1]),
(835,#v[1,2,0,6,5,4,3]),
(298,#v[0,1,2,3,4,5,6]),
(498,#v[0,1,2,3,4,5,6]),
(359,#v[0,1,2,3,5,6,4]),
(564,#v[0,6,2,3,5,4,1]),
(572,#v[0,6,2,3,5,4,1]),
(342,#v[1,2,0,6,5,4,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 39) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 39 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent039
