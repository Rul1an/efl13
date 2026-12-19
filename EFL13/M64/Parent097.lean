module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent097
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,20),(1,46),(2,3),(3,32),(4,0),(5,48),(6,0),(7,5),(8,18),(9,0),(10,9),(11,0),(12,8)]
private theorem fromParent : baseCells (EFL66.models 97) = concreteCells := by decide +kernel
private def links : List Link := [
(25,#v[5,3,6,4,0,1,2]),
(164,#v[0,2,1,3,4,5,6]),
(25,#v[0,6,3,1,5,4,2]),
(52,#v[4,3,6,5,0,1,2]),
(27,#v[4,3,6,5,0,1,2]),
(37,#v[5,3,6,4,0,2,1]),
(388,#v[0,1,2,3,4,6,5]),
(87,#v[0,1,2,3,4,5,6]),
(94,#v[0,2,3,1,5,6,4]),
(379,#v[4,1,2,6,0,3,5]),
(94,#v[5,3,2,6,0,1,4]),
(37,#v[0,6,3,2,5,4,1]),
(87,#v[4,2,1,5,0,3,6]),
(388,#v[4,2,1,6,0,3,5]),
(52,#v[0,6,3,1,4,5,2]),
(27,#v[0,6,3,1,4,5,2]),
(381,#v[0,1,2,3,4,6,5]),
(94,#v[5,2,3,6,0,1,4]),
(52,#v[4,6,3,5,0,1,2]),
(98,#v[4,1,2,6,0,3,5]),
(99,#v[4,1,2,6,0,3,5]),
(25,#v[5,6,3,4,0,1,2]),
(37,#v[0,3,6,2,5,4,1]),
(27,#v[4,6,3,5,0,1,2]),
(37,#v[5,6,3,4,0,2,1]),
(378,#v[0,1,2,3,4,6,5]),
(87,#v[4,1,2,5,0,3,6]),
(83,#v[0,1,2,6,4,5,3]),
(98,#v[0,1,2,3,4,6,5]),
(388,#v[4,1,2,6,0,3,5]),
(388,#v[0,2,1,3,4,6,5]),
(917,#v[4,1,2,6,0,3,5]),
(378,#v[4,1,2,6,0,3,5]),
(381,#v[4,1,2,6,0,3,5]),
(164,#v[0,1,2,3,4,5,6]),
(52,#v[0,3,6,1,4,5,2]),
(87,#v[0,2,1,3,4,5,6]),
(94,#v[0,3,2,1,5,6,4]),
(27,#v[0,3,6,1,4,5,2]),
(25,#v[0,3,6,1,5,4,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 97) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 97 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent097
