module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent096
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,18),(1,20),(2,5),(3,46),(4,8),(5,9),(6,0),(7,16),(8,32),(9,0),(10,3),(11,0),(12,32)]
private theorem fromParent : baseCells (EFL66.models 96) = concreteCells := by decide +kernel
private def links : List Link := [
(138,#v[0,3,6,1,5,4,2]),
(481,#v[0,1,2,3,4,5,6]),
(161,#v[0,1,2,3,4,5,6]),
(429,#v[0,3,1,2,4,6,5]),
(94,#v[0,3,1,2,4,6,5]),
(401,#v[0,2,1,3,4,5,6]),
(76,#v[0,2,1,3,4,5,6]),
(372,#v[0,2,1,3,4,6,5]),
(911,#v[0,2,1,3,4,6,5]),
(429,#v[0,1,3,2,4,6,5]),
(94,#v[0,1,3,2,4,6,5]),
(138,#v[0,6,3,1,5,4,2]),
(401,#v[0,1,2,3,4,5,6]),
(76,#v[0,1,2,3,4,5,6]),
(372,#v[0,1,2,3,4,6,5]),
(911,#v[0,1,2,3,4,6,5]),
(481,#v[0,2,1,3,4,5,6]),
(161,#v[0,2,1,3,4,5,6]),
(300,#v[0,3,6,1,4,5,2]),
(197,#v[0,3,6,2,4,5,1]),
(190,#v[0,3,6,2,5,4,1]),
(275,#v[6,3,1,5,0,4,2]),
(480,#v[0,1,2,3,4,5,6]),
(954,#v[0,1,2,3,4,5,6]),
(92,#v[6,3,2,5,0,4,1]),
(379,#v[4,1,2,6,0,5,3]),
(903,#v[0,1,2,3,4,6,5]),
(438,#v[0,1,2,3,4,6,5]),
(419,#v[0,1,2,3,4,6,5]),
(932,#v[0,1,2,3,4,6,5]),
(300,#v[0,6,3,1,4,5,2]),
(102,#v[0,1,2,3,4,6,5]),
(197,#v[0,6,3,2,4,5,1]),
(190,#v[0,6,3,2,5,4,1]),
(380,#v[4,1,2,6,0,5,3]),
(396,#v[0,1,2,6,4,5,3]),
(895,#v[0,1,2,6,4,5,3]),
(110,#v[4,2,3,6,0,5,1]),
(384,#v[0,1,2,3,4,6,5]),
(918,#v[0,1,2,3,4,6,5]),
(275,#v[6,1,3,5,0,4,2]),
(905,#v[0,1,2,3,4,6,5]),
(480,#v[0,2,1,3,4,5,6]),
(954,#v[0,2,1,3,4,5,6]),
(1368,#v[0,1,2,3,4,6,5]),
(92,#v[6,2,3,5,0,4,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 96) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 96 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent096
