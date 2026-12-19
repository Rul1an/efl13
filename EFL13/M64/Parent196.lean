module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent196
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,24),(1,41),(2,4),(3,3),(4,16),(5,5),(6,0),(7,0),(8,50),(9,0),(10,0),(11,32),(12,14)]
private theorem fromParent : baseCells (EFL66.models 196) = concreteCells := by decide +kernel
private def links : List Link := [
(12,#v[1,6,0,3,5,4,2]),
(135,#v[1,2,0,6,5,4,3]),
(28,#v[1,2,0,6,5,4,3]),
(41,#v[1,6,0,2,5,4,3]),
(35,#v[0,6,2,4,5,3,1]),
(53,#v[0,1,3,6,4,2,5]),
(39,#v[0,2,4,6,5,1,3]),
(262,#v[0,1,2,6,4,3,5]),
(48,#v[0,1,2,6,5,3,4]),
(27,#v[1,2,0,6,4,5,3]),
(136,#v[1,2,0,6,5,4,3]),
(45,#v[0,1,2,6,4,5,3]),
(250,#v[0,1,2,6,5,3,4]),
(28,#v[2,6,1,4,3,5,0]),
(48,#v[1,6,0,3,4,5,2]),
(21,#v[2,6,0,3,5,4,1]),
(137,#v[1,2,0,6,5,4,3]),
(9,#v[5,6,3,4,1,2,0]),
(395,#v[0,2,1,6,5,3,4]),
(77,#v[0,2,1,6,5,3,4]),
(124,#v[0,2,1,6,5,3,4]),
(43,#v[4,6,5,2,0,3,1]),
(21,#v[3,6,5,4,1,2,0]),
(232,#v[3,6,1,0,2,4,5]),
(42,#v[0,6,1,3,5,4,2]),
(163,#v[4,2,5,1,0,6,3]),
(36,#v[5,6,4,3,0,1,2]),
(273,#v[0,1,2,6,4,3,5]),
(50,#v[0,1,2,6,5,3,4]),
(164,#v[0,1,3,2,4,6,5]),
(25,#v[5,6,4,3,0,2,1]),
(486,#v[0,1,4,2,3,6,5]),
(166,#v[1,0,6,2,4,5,3]),
(165,#v[0,1,4,2,3,6,5]),
(251,#v[0,1,2,6,5,3,4]),
(776,#v[0,1,2,6,4,3,5]),
(286,#v[0,1,2,6,5,3,4]),
(481,#v[0,1,3,2,4,6,5]),
(161,#v[0,1,3,2,4,6,5])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 196) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 196 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent196
