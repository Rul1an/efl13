module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent034
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,18),(2,8),(3,6),(4,60),(5,3),(6,0),(7,32),(8,0),(9,16),(10,5),(11,0),(12,32)]
private theorem fromParent : baseCells (EFL66.models 34) = concreteCells := by decide +kernel
private def links : List Link := [
(320,#v[0,1,2,3,4,5,6]),
(55,#v[0,1,2,3,4,5,6]),
(402,#v[0,1,2,3,4,5,6]),
(77,#v[0,1,2,3,4,5,6]),
(85,#v[0,1,2,3,4,5,6]),
(316,#v[0,1,2,6,4,5,3]),
(834,#v[1,0,2,6,3,5,4]),
(341,#v[1,0,2,6,3,5,4]),
(72,#v[0,1,2,6,4,5,3]),
(341,#v[0,1,2,3,6,5,4]),
(72,#v[1,0,2,4,6,5,3]),
(85,#v[1,0,2,4,3,5,6]),
(316,#v[1,0,2,4,6,5,3]),
(834,#v[0,1,2,3,6,5,4]),
(402,#v[1,0,2,4,3,5,6]),
(77,#v[1,0,2,4,3,5,6]),
(428,#v[0,1,2,3,4,5,6]),
(92,#v[0,1,2,3,4,5,6]),
(197,#v[4,1,6,3,2,5,0]),
(534,#v[1,0,2,4,3,5,6]),
(177,#v[1,6,4,2,5,3,0]),
(205,#v[6,0,3,4,2,5,1]),
(334,#v[0,1,2,3,4,6,5]),
(881,#v[0,1,2,3,4,6,5]),
(355,#v[0,1,2,3,4,6,5]),
(389,#v[1,0,2,4,3,5,6]),
(60,#v[0,1,2,3,4,6,5]),
(189,#v[0,3,6,2,5,4,1]),
(197,#v[1,4,6,2,3,5,0]),
(373,#v[0,1,2,3,4,5,6]),
(912,#v[0,1,2,3,4,5,6]),
(389,#v[0,1,2,3,4,5,6]),
(189,#v[3,0,6,5,2,4,1]),
(515,#v[0,1,2,3,4,5,6]),
(837,#v[0,1,2,3,4,6,5]),
(526,#v[0,1,2,3,4,5,6]),
(1012,#v[0,1,2,3,4,5,6]),
(534,#v[0,1,2,3,4,5,6]),
(177,#v[6,1,4,5,2,3,0]),
(839,#v[0,1,2,3,4,6,5]),
(334,#v[1,0,2,4,3,6,5]),
(373,#v[1,0,2,4,3,5,6]),
(881,#v[1,0,2,4,3,6,5]),
(912,#v[1,0,2,4,3,5,6]),
(1336,#v[0,1,2,3,4,6,5]),
(428,#v[1,0,2,4,3,5,6]),
(92,#v[1,0,2,4,3,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 34) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 34 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent034
