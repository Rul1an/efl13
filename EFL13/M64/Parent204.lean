module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent204
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,8),(2,2),(3,4),(4,32),(5,16),(6,14),(7,16),(8,0),(9,49),(10,8),(11,3),(12,32)]
private theorem fromParent : baseCells (EFL66.models 204) = concreteCells := by decide +kernel
private def links : List Link := [
(921,#v[2,0,6,3,4,5,1]),
(988,#v[1,4,6,2,5,3,0]),
(988,#v[1,4,6,2,3,5,0]),
(1206,#v[0,1,6,3,4,5,2]),
(946,#v[2,1,6,4,5,3,0]),
(946,#v[2,1,6,4,3,5,0]),
(1262,#v[1,0,6,3,4,5,2]),
(616,#v[6,5,3,4,1,2,0]),
(1216,#v[0,2,6,4,5,3,1]),
(1216,#v[0,2,6,4,3,5,1]),
(1025,#v[2,0,1,6,4,5,3]),
(753,#v[4,1,6,2,5,3,0]),
(753,#v[4,1,6,2,3,5,0]),
(1314,#v[1,0,2,6,4,5,3]),
(819,#v[3,0,6,2,4,5,1]),
(753,#v[4,6,1,2,5,3,0]),
(753,#v[4,6,1,2,3,5,0]),
(1314,#v[1,2,0,6,4,5,3]),
(819,#v[3,6,0,2,4,5,1]),
(921,#v[2,6,0,3,4,5,1]),
(610,#v[6,4,5,3,1,2,0]),
(1162,#v[0,1,2,6,5,3,4]),
(988,#v[1,6,4,2,5,3,0]),
(1162,#v[0,1,2,6,3,5,4]),
(988,#v[1,6,4,2,3,5,0]),
(1104,#v[0,1,2,6,3,4,5]),
(1206,#v[0,6,1,3,4,5,2]),
(1031,#v[3,0,1,6,5,4,2]),
(1031,#v[3,0,1,6,4,5,2]),
(1406,#v[2,0,1,6,4,5,3]),
(1026,#v[2,0,1,6,4,5,3]),
(824,#v[1,0,2,6,4,5,3]),
(1317,#v[1,0,2,6,5,4,3]),
(1317,#v[1,0,2,6,4,5,3]),
(1315,#v[1,0,2,6,4,5,3]),
(824,#v[1,2,0,6,4,5,3]),
(1317,#v[1,2,0,6,5,4,3]),
(946,#v[2,6,1,4,5,3,0]),
(1317,#v[1,2,0,6,4,5,3]),
(946,#v[2,6,1,4,3,5,0]),
(1315,#v[1,2,0,6,4,5,3]),
(1262,#v[1,6,0,3,4,5,2]),
(605,#v[6,4,5,3,1,2,0]),
(1164,#v[0,1,2,6,4,5,3]),
(616,#v[6,3,5,4,1,2,0]),
(1215,#v[0,2,3,5,6,1,4]),
(1216,#v[0,6,2,4,5,3,1]),
(1215,#v[0,2,3,5,1,6,4]),
(1216,#v[0,6,2,4,3,5,1]),
(1099,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 204) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 204 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent204
