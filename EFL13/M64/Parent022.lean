module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent022
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,24),(1,40),(2,0),(3,18),(4,0),(5,0),(6,52),(7,9),(8,3),(9,5),(10,32),(11,0),(12,6)]
private theorem fromParent : baseCells (EFL66.models 22) = concreteCells := by decide +kernel
private def links : List Link := [
(359,#v[2,0,1,4,3,6,5]),
(207,#v[0,1,2,3,4,5,6]),
(158,#v[0,1,2,3,4,5,6]),
(62,#v[2,0,1,4,3,6,5]),
(109,#v[0,1,2,3,4,5,6]),
(20,#v[4,5,3,1,6,0,2]),
(26,#v[0,1,2,3,4,5,6]),
(9,#v[0,1,2,3,4,5,6]),
(65,#v[0,2,1,3,4,6,5]),
(356,#v[2,0,1,4,3,6,5]),
(199,#v[4,2,1,3,0,6,5]),
(154,#v[4,1,2,3,0,6,5]),
(103,#v[0,1,2,3,4,5,6]),
(28,#v[0,1,2,3,4,5,6]),
(322,#v[1,2,0,4,6,3,5]),
(73,#v[0,1,2,3,4,5,6]),
(159,#v[0,1,2,3,4,5,6]),
(70,#v[2,1,0,5,6,3,4]),
(889,#v[2,0,1,4,3,6,5]),
(352,#v[0,1,2,3,4,5,6]),
(416,#v[3,0,1,4,2,6,5]),
(576,#v[0,1,2,3,4,5,6]),
(282,#v[3,4,6,0,1,2,5]),
(357,#v[2,0,1,4,3,6,5]),
(307,#v[4,3,6,1,0,2,5]),
(72,#v[0,1,2,3,4,5,6]),
(198,#v[0,1,2,3,4,5,6]),
(90,#v[3,0,1,4,2,6,5]),
(132,#v[0,1,2,3,4,5,6]),
(200,#v[0,1,2,3,4,5,6]),
(93,#v[3,5,6,0,2,1,4]),
(152,#v[4,3,6,1,0,2,5]),
(5,#v[2,1,0,5,6,3,4]),
(9,#v[3,5,6,0,2,1,4]),
(20,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 22) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 22 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent022
