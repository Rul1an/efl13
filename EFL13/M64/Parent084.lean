module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent084
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,20),(1,24),(2,8),(3,9),(4,0),(5,38),(6,3),(7,0),(8,32),(9,5),(10,0),(11,32),(12,18)]
private theorem fromParent : baseCells (EFL66.models 84) = concreteCells := by decide +kernel
private def links : List Link := [
(307,#v[4,3,6,1,0,5,2]),
(156,#v[0,6,3,1,4,5,2]),
(152,#v[4,3,6,1,0,5,2]),
(575,#v[2,0,1,4,3,6,5]),
(194,#v[2,0,1,4,3,6,5]),
(484,#v[0,2,1,3,4,5,6]),
(950,#v[1,0,2,4,3,6,5]),
(466,#v[1,0,2,4,3,6,5]),
(162,#v[0,2,1,3,4,5,6]),
(380,#v[0,1,2,3,4,5,6]),
(575,#v[3,1,0,4,2,6,5]),
(1031,#v[2,0,1,4,3,6,5]),
(550,#v[2,0,1,4,3,6,5]),
(575,#v[3,0,1,4,2,6,5]),
(194,#v[3,1,0,4,2,6,5]),
(194,#v[3,0,1,4,2,6,5]),
(435,#v[0,2,3,1,4,6,5]),
(307,#v[0,6,3,1,4,5,2]),
(1035,#v[2,0,1,4,3,6,5]),
(560,#v[2,0,1,4,3,6,5]),
(307,#v[0,3,6,1,4,5,2]),
(307,#v[4,6,3,1,0,5,2]),
(152,#v[0,6,3,1,4,5,2]),
(152,#v[0,3,6,1,4,5,2]),
(152,#v[4,6,3,1,0,5,2]),
(156,#v[4,6,3,1,0,5,2]),
(380,#v[4,1,2,3,0,5,6]),
(1031,#v[3,0,1,4,2,6,5]),
(550,#v[3,0,1,4,2,6,5]),
(575,#v[2,1,0,4,3,6,5]),
(194,#v[2,1,0,4,3,6,5]),
(916,#v[0,1,2,3,4,6,5]),
(950,#v[3,2,0,4,1,6,5]),
(466,#v[3,2,0,4,1,6,5]),
(1027,#v[2,0,1,4,3,6,5]),
(950,#v[3,0,2,4,1,6,5]),
(1418,#v[2,0,1,4,3,6,5]),
(950,#v[1,2,0,4,3,6,5]),
(466,#v[3,0,2,4,1,6,5]),
(466,#v[1,2,0,4,3,6,5]),
(484,#v[0,1,2,3,4,5,6]),
(162,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 84) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 84 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent084
