module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent114
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,8),(1,9),(2,32),(3,16),(4,0),(5,3),(6,32),(7,8),(8,18),(9,5),(10,4),(11,38),(12,16)]
private theorem fromParent : baseCells (EFL66.models 114) = concreteCells := by decide +kernel
private def links : List Link := [
(740,#v[0,1,2,3,4,6,5]),
(1271,#v[0,1,2,3,4,6,5]),
(959,#v[0,6,3,2,5,4,1]),
(755,#v[0,1,2,3,5,6,4]),
(981,#v[0,3,6,2,5,4,1]),
(751,#v[4,6,1,3,5,2,0]),
(1288,#v[0,1,2,3,4,6,5]),
(958,#v[0,6,3,2,4,5,1]),
(979,#v[0,3,6,2,4,5,1]),
(951,#v[1,2,0,4,5,6,3]),
(670,#v[0,2,3,1,5,6,4]),
(1181,#v[0,6,3,1,5,4,2]),
(1290,#v[0,1,2,3,5,6,4]),
(1191,#v[0,3,6,1,4,5,2]),
(1370,#v[0,2,1,3,5,6,4]),
(1210,#v[0,2,3,1,5,6,4]),
(993,#v[0,6,2,3,5,4,1]),
(978,#v[0,3,6,2,5,4,1]),
(950,#v[1,2,0,4,5,6,3]),
(815,#v[1,0,2,5,3,6,4]),
(1308,#v[1,0,2,4,3,6,5]),
(797,#v[0,1,2,4,5,6,3]),
(1038,#v[0,3,2,6,5,4,1]),
(1317,#v[1,0,2,5,3,6,4]),
(1037,#v[0,3,2,6,4,5,1]),
(954,#v[0,1,3,6,4,5,2]),
(1299,#v[0,1,2,4,5,6,3]),
(1410,#v[2,1,0,5,4,6,3]),
(1260,#v[0,1,2,3,4,5,6]),
(949,#v[0,3,1,6,5,4,2]),
(1310,#v[1,0,2,4,3,6,5]),
(966,#v[6,1,4,5,2,3,0]),
(781,#v[1,0,6,5,2,3,4]),
(1016,#v[2,0,1,5,3,6,4]),
(1195,#v[0,6,1,3,5,4,2]),
(1255,#v[0,1,2,3,4,6,5]),
(1322,#v[0,1,6,3,5,4,2]),
(1357,#v[0,1,2,3,4,6,5]),
(920,#v[2,6,0,4,5,3,1]),
(953,#v[0,1,6,3,5,4,2]),
(817,#v[3,6,0,5,4,2,1]),
(1178,#v[6,0,4,5,1,3,2]),
(1266,#v[1,0,6,5,2,3,4]),
(1412,#v[2,0,1,5,3,6,4]),
(1256,#v[0,1,2,3,4,5,6]),
(894,#v[1,6,0,4,5,3,2]),
(1261,#v[1,6,0,4,5,3,2]),
(1321,#v[0,1,6,3,5,4,2]),
(1374,#v[1,2,0,4,5,6,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 114) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 114 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent114
