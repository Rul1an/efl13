module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent041
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,24),(1,42),(2,6),(3,3),(4,0),(5,32),(6,0),(7,9),(8,0),(9,52),(10,0),(11,16),(12,5)]
private theorem fromParent : baseCells (EFL66.models 41) = concreteCells := by decide +kernel
private def links : List Link := [
(97,#v[0,1,3,2,4,6,5]),
(8,#v[0,1,3,2,4,6,5]),
(196,#v[0,1,2,3,4,5,6]),
(36,#v[0,1,2,3,4,5,6]),
(56,#v[0,1,2,3,4,6,5]),
(348,#v[0,1,2,3,4,6,5]),
(150,#v[1,0,3,2,4,6,5]),
(24,#v[1,0,3,2,4,6,5]),
(341,#v[0,2,1,3,4,6,5]),
(72,#v[1,2,0,4,3,6,5]),
(143,#v[0,1,2,3,4,5,6]),
(27,#v[0,1,2,3,4,5,6]),
(91,#v[0,2,3,1,4,6,5]),
(427,#v[0,2,3,1,4,6,5]),
(127,#v[0,1,2,3,4,5,6]),
(158,#v[1,2,4,0,3,6,5]),
(11,#v[0,1,2,3,4,5,6]),
(26,#v[1,2,4,0,3,6,5]),
(22,#v[0,1,2,3,4,5,6]),
(194,#v[0,1,2,3,4,5,6]),
(575,#v[0,1,2,3,4,5,6]),
(192,#v[0,1,2,3,4,5,6]),
(208,#v[0,1,2,3,4,5,6]),
(38,#v[4,5,6,3,0,1,2]),
(342,#v[0,1,2,3,4,6,5]),
(69,#v[1,0,2,6,5,3,4]),
(64,#v[0,1,2,3,4,6,5]),
(191,#v[2,0,3,1,4,6,5]),
(363,#v[2,0,1,3,4,6,5]),
(886,#v[0,1,2,3,4,6,5]),
(411,#v[0,1,3,2,4,6,5]),
(361,#v[0,1,2,3,4,6,5]),
(573,#v[2,0,3,1,4,6,5]),
(55,#v[0,1,2,6,5,4,3]),
(73,#v[2,1,0,4,3,6,5]),
(207,#v[2,1,4,0,3,6,5]),
(5,#v[0,1,2,6,5,4,3]),
(20,#v[3,5,6,4,1,2,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 41) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 41 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent041
