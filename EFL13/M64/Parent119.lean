module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent119
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,16),(2,0),(3,0),(4,32),(5,5),(6,4),(7,46),(8,18),(9,3),(10,8),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 119) = concreteCells := by decide +kernel
private def links : List Link := [
(827,#v[0,1,3,6,4,5,2]),
(579,#v[0,2,3,6,4,5,1]),
(565,#v[0,3,2,6,4,5,1]),
(1260,#v[0,1,2,6,4,5,3]),
(685,#v[0,2,3,6,5,4,1]),
(816,#v[0,3,1,6,4,5,2]),
(763,#v[0,1,2,3,4,5,6]),
(571,#v[0,3,2,6,5,4,1]),
(580,#v[0,2,3,6,5,4,1]),
(463,#v[0,3,1,6,5,4,2]),
(1286,#v[0,1,2,3,4,6,5]),
(737,#v[0,1,2,3,4,6,5]),
(827,#v[0,1,6,3,4,5,2]),
(913,#v[0,1,2,3,4,6,5]),
(722,#v[0,1,2,3,4,5,6]),
(645,#v[6,0,4,5,1,3,2]),
(913,#v[0,1,3,2,4,6,5]),
(579,#v[0,2,6,3,4,5,1]),
(374,#v[0,1,2,3,4,6,5]),
(492,#v[6,1,4,5,2,3,0]),
(374,#v[0,1,3,2,4,6,5]),
(565,#v[0,3,6,2,4,5,1]),
(517,#v[0,6,2,3,4,5,1]),
(438,#v[0,3,1,2,5,6,4]),
(517,#v[0,6,3,2,4,5,1]),
(1269,#v[0,1,2,3,4,6,5]),
(1260,#v[0,1,6,2,4,5,3]),
(1365,#v[0,1,2,3,4,6,5]),
(1267,#v[0,1,2,3,4,6,5]),
(1273,#v[0,1,2,3,4,6,5]),
(1399,#v[0,1,2,3,4,5,6]),
(1365,#v[0,1,3,2,4,6,5]),
(685,#v[0,2,6,3,5,4,1]),
(901,#v[0,1,2,3,4,6,5]),
(717,#v[0,1,2,3,4,6,5]),
(674,#v[0,6,2,3,5,4,1]),
(901,#v[0,1,3,2,4,6,5]),
(763,#v[0,1,3,2,4,5,6]),
(816,#v[0,3,6,1,4,5,2]),
(911,#v[0,2,1,3,5,6,4]),
(803,#v[0,6,1,3,5,4,2]),
(932,#v[0,3,1,2,5,6,4]),
(911,#v[0,2,3,1,5,6,4]),
(803,#v[0,6,3,1,5,4,2]),
(580,#v[0,2,6,3,5,4,1]),
(571,#v[0,3,6,2,5,4,1]),
(388,#v[0,2,1,3,5,6,4]),
(519,#v[0,6,2,3,5,4,1]),
(381,#v[4,6,1,2,5,3,0]),
(388,#v[0,2,3,1,5,6,4]),
(519,#v[0,6,3,2,5,4,1]),
(463,#v[0,3,6,1,5,4,2]),
(437,#v[0,3,1,2,5,6,4]),
(539,#v[0,6,2,3,5,4,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 119) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 119 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent119
