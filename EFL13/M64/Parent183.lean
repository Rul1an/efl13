module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent183
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,22),(2,5),(3,32),(4,0),(5,16),(6,0),(7,0),(8,4),(9,57),(10,32),(11,8),(12,3)]
private theorem fromParent : baseCells (EFL66.models 183) = concreteCells := by decide +kernel
private def links : List Link := [
(166,#v[0,1,6,5,3,4,2]),
(311,#v[0,1,6,4,3,5,2]),
(169,#v[0,1,6,4,3,5,2]),
(258,#v[0,1,2,5,6,3,4]),
(45,#v[0,1,2,5,6,3,4]),
(192,#v[2,1,0,5,6,4,3]),
(250,#v[0,1,2,3,6,4,5]),
(762,#v[0,1,2,3,6,4,5]),
(528,#v[2,1,0,4,6,5,3]),
(85,#v[4,6,1,3,2,5,0]),
(249,#v[0,1,2,3,6,5,4]),
(113,#v[2,0,4,1,6,5,3]),
(756,#v[0,1,2,3,6,5,4]),
(391,#v[1,0,3,2,6,5,4]),
(265,#v[1,0,6,2,3,5,4]),
(164,#v[1,0,6,3,2,5,4]),
(87,#v[2,0,6,1,3,5,4]),
(481,#v[1,0,6,3,2,5,4]),
(763,#v[1,0,6,2,3,5,4]),
(401,#v[2,0,6,1,3,5,4]),
(130,#v[2,0,6,1,3,5,4]),
(294,#v[1,0,2,3,6,4,5]),
(813,#v[1,0,2,3,6,4,5]),
(521,#v[2,1,0,4,6,5,3]),
(304,#v[1,0,2,3,6,5,4]),
(227,#v[0,6,1,5,3,4,2]),
(189,#v[2,1,0,4,6,5,3]),
(52,#v[1,0,2,3,6,5,4]),
(161,#v[2,6,4,5,1,3,0]),
(198,#v[2,1,0,4,6,5,3]),
(77,#v[2,6,0,5,3,4,1]),
(136,#v[6,2,5,1,4,3,0]),
(803,#v[1,0,2,3,6,4,5]),
(517,#v[2,0,1,3,6,5,4]),
(300,#v[1,0,2,3,6,5,4]),
(212,#v[1,6,0,5,2,4,3]),
(1312,#v[1,0,2,3,6,4,5]),
(1000,#v[2,0,1,3,6,5,4]),
(800,#v[1,0,2,3,6,4,5]),
(816,#v[1,0,2,3,6,5,4]),
(600,#v[2,1,0,3,6,5,4]),
(515,#v[2,0,1,3,6,5,4]),
(565,#v[2,0,1,3,6,5,4]),
(251,#v[1,6,0,5,3,4,2]),
(250,#v[6,1,5,0,3,4,2]),
(197,#v[2,0,1,3,6,5,4]),
(112,#v[2,6,0,5,3,4,1]),
(138,#v[6,2,5,1,3,4,0]),
(85,#v[2,6,0,4,3,5,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 183) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 183 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent183
