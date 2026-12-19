module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent023
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,18),(1,24),(2,0),(3,0),(4,44),(5,6),(6,0),(7,16),(8,32),(9,9),(10,3),(11,5),(12,32)]
private theorem fromParent : baseCells (EFL66.models 23) = concreteCells := by decide +kernel
private def links : List Link := [
(930,#v[0,3,1,2,4,6,5]),
(341,#v[0,1,2,3,4,5,6]),
(414,#v[0,3,1,2,4,6,5]),
(363,#v[0,1,2,3,4,5,6]),
(472,#v[0,1,2,3,4,5,6]),
(69,#v[0,2,1,6,5,4,3]),
(142,#v[0,1,2,3,4,5,6]),
(884,#v[0,2,1,3,4,6,5]),
(427,#v[0,1,2,3,4,5,6]),
(339,#v[0,2,1,3,4,6,5]),
(573,#v[0,1,2,3,4,5,6]),
(470,#v[0,1,2,3,4,5,6]),
(91,#v[0,1,2,3,4,5,6]),
(191,#v[0,1,2,3,4,5,6]),
(139,#v[0,1,2,3,4,5,6]),
(879,#v[0,1,2,3,4,6,5]),
(934,#v[0,3,2,1,4,6,5]),
(1356,#v[0,2,1,3,4,6,5]),
(890,#v[0,2,1,3,4,6,5]),
(882,#v[0,2,1,3,4,6,5]),
(891,#v[2,1,0,3,4,6,5]),
(1037,#v[2,3,0,1,4,6,5]),
(950,#v[0,1,2,3,4,5,6]),
(352,#v[1,0,2,4,3,6,5]),
(565,#v[0,1,2,3,4,5,6]),
(282,#v[4,1,6,3,0,5,2]),
(422,#v[0,3,2,1,4,6,5]),
(453,#v[0,1,2,3,4,5,6]),
(358,#v[0,2,1,3,4,6,5]),
(322,#v[0,1,2,6,4,5,3]),
(576,#v[2,4,1,0,3,6,5]),
(476,#v[0,1,2,3,4,5,6]),
(318,#v[0,2,1,6,5,4,3]),
(568,#v[2,3,0,1,4,6,5]),
(466,#v[0,1,2,3,4,5,6]),
(197,#v[0,1,2,3,4,5,6]),
(93,#v[5,2,6,3,0,4,1]),
(129,#v[0,1,2,3,4,5,6]),
(124,#v[0,1,2,3,4,5,6]),
(70,#v[0,2,1,6,5,4,3]),
(200,#v[2,4,1,0,3,6,5]),
(153,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 23) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 23 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent023
