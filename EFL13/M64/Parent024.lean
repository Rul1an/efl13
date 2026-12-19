module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent024
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,18),(2,8),(3,6),(4,28),(5,3),(6,32),(7,32),(8,32),(9,16),(10,5),(11,0),(12,0)]
private theorem fromParent : baseCells (EFL66.models 24) = concreteCells := by decide +kernel
private def links : List Link := [
(319,#v[0,1,2,3,4,5,6]),
(857,#v[0,2,1,6,4,5,3]),
(399,#v[0,1,2,3,4,5,6]),
(410,#v[4,1,6,3,0,5,2]),
(926,#v[0,1,2,3,4,5,6]),
(361,#v[2,0,1,6,3,5,4]),
(850,#v[2,0,1,6,3,5,4]),
(886,#v[2,0,1,6,3,5,4]),
(1332,#v[2,0,1,6,3,5,4]),
(361,#v[0,2,1,3,6,5,4]),
(410,#v[1,4,6,0,3,5,2]),
(886,#v[0,2,1,3,6,5,4]),
(399,#v[1,0,2,4,3,5,6]),
(850,#v[0,2,1,3,6,5,4]),
(926,#v[1,0,2,4,3,5,6]),
(1332,#v[0,2,1,3,6,5,4]),
(425,#v[0,1,2,3,4,5,6]),
(450,#v[4,2,6,3,0,5,1]),
(936,#v[0,3,2,1,6,5,4]),
(533,#v[1,0,2,4,3,5,6]),
(577,#v[6,0,3,4,2,5,1]),
(1017,#v[2,4,1,0,6,5,3]),
(415,#v[3,0,1,6,2,5,4]),
(409,#v[1,4,6,0,3,5,2]),
(929,#v[0,3,1,2,6,5,4]),
(450,#v[2,4,6,0,3,5,1]),
(928,#v[3,0,1,6,2,5,4]),
(779,#v[1,4,6,0,3,5,2]),
(1302,#v[3,0,1,6,2,4,5]),
(409,#v[4,1,6,3,0,5,2]),
(908,#v[0,1,2,3,4,5,6]),
(779,#v[4,1,6,3,0,5,2]),
(1371,#v[0,1,2,3,4,5,6]),
(519,#v[0,1,2,3,4,5,6]),
(1007,#v[0,1,2,3,4,5,6]),
(839,#v[0,1,2,3,4,5,6]),
(1336,#v[0,1,2,3,4,5,6]),
(533,#v[0,1,2,3,4,5,6]),
(1006,#v[0,1,2,3,4,5,6]),
(1017,#v[4,2,1,6,0,5,3]),
(1413,#v[0,1,2,3,4,5,6]),
(425,#v[1,0,2,4,3,5,6]),
(929,#v[3,0,1,6,2,5,4]),
(908,#v[1,0,2,4,3,5,6]),
(1303,#v[3,0,1,6,2,4,5]),
(936,#v[3,0,2,6,1,5,4]),
(1302,#v[0,3,1,2,6,4,5]),
(1371,#v[1,0,2,4,3,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 24) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 24 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent024
