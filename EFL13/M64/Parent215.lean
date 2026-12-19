module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent215
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,4),(1,5),(2,25),(3,16),(4,16),(5,0),(6,8),(7,4),(8,3),(9,2),(10,42),(11,32),(12,32)]
private theorem fromParent : baseCells (EFL66.models 215) = concreteCells := by decide +kernel
private def links : List Link := [
(1150,#v[0,2,1,6,5,4,3]),
(895,#v[1,0,4,6,5,3,2]),
(592,#v[1,3,0,6,5,4,2]),
(1199,#v[0,3,1,6,2,5,4]),
(718,#v[6,5,3,1,2,4,0]),
(965,#v[1,6,2,4,3,5,0]),
(747,#v[4,1,2,6,3,5,0]),
(658,#v[0,3,1,6,2,5,4]),
(612,#v[4,5,1,6,2,3,0]),
(1400,#v[0,3,2,1,6,5,4]),
(1189,#v[0,6,1,3,5,4,2]),
(1263,#v[0,1,2,6,3,5,4]),
(1105,#v[0,2,1,6,3,5,4]),
(1108,#v[0,2,1,6,3,5,4]),
(978,#v[1,6,2,3,5,4,0]),
(950,#v[3,0,4,2,5,6,1]),
(755,#v[4,6,3,1,5,2,0]),
(968,#v[1,6,2,4,5,3,0]),
(820,#v[3,0,4,6,5,2,1]),
(1216,#v[0,2,5,6,1,4,3]),
(713,#v[6,5,3,1,2,4,0]),
(1015,#v[1,2,6,4,3,5,0]),
(600,#v[1,3,4,6,0,5,2]),
(990,#v[1,4,6,5,2,3,0]),
(1402,#v[0,2,5,1,6,4,3]),
(1299,#v[1,0,6,3,5,4,2]),
(1083,#v[0,1,4,6,2,5,3]),
(1072,#v[2,0,5,6,4,1,3]),
(949,#v[2,1,6,3,5,4,0]),
(797,#v[3,6,4,1,5,2,0]),
(818,#v[3,0,5,6,4,2,1]),
(1260,#v[1,0,4,6,5,3,2]),
(1071,#v[2,0,4,6,5,1,3]),
(816,#v[3,0,4,6,5,2,1]),
(1178,#v[6,4,5,0,2,3,1]),
(1082,#v[1,6,3,4,2,5,0]),
(1266,#v[1,0,5,6,4,3,2]),
(1211,#v[0,2,3,6,1,5,4]),
(1197,#v[0,1,3,6,2,4,5]),
(761,#v[6,3,5,1,2,4,0]),
(952,#v[3,0,5,2,4,6,1]),
(743,#v[6,4,5,1,2,3,0]),
(626,#v[6,3,5,4,1,2,0]),
(822,#v[3,0,5,6,4,2,1]),
(1080,#v[2,6,4,1,5,3,0]),
(1396,#v[3,0,4,1,5,6,2]),
(1193,#v[3,6,4,0,5,2,1]),
(1060,#v[2,6,4,3,5,1,0]),
(1191,#v[3,0,4,6,5,2,1]),
(796,#v[3,6,4,1,5,2,0]),
(684,#v[3,0,4,6,5,1,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 215) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 215 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent215
