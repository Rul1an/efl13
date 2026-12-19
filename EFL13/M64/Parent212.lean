module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent212
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,4),(2,32),(3,1),(4,24),(5,42),(6,5),(7,16),(8,32),(9,2),(10,4),(11,8),(12,16)]
private theorem fromParent : baseCells (EFL66.models 212) = concreteCells := by decide +kernel
private def links : List Link := [
(1186,#v[2,6,1,4,5,3,0]),
(1189,#v[2,6,1,3,5,4,0]),
(1183,#v[2,6,1,4,3,5,0]),
(1191,#v[2,6,1,3,4,5,0]),
(1207,#v[2,6,4,3,5,1,0]),
(1160,#v[3,6,5,4,1,2,0]),
(1298,#v[3,6,5,1,4,2,0]),
(1242,#v[3,6,5,1,2,4,0]),
(1235,#v[0,3,2,6,5,4,1]),
(1108,#v[4,5,1,6,3,2,0]),
(1134,#v[5,6,3,4,1,2,0]),
(1279,#v[4,1,3,6,5,2,0]),
(1271,#v[5,6,3,1,4,2,0]),
(1228,#v[0,3,2,6,4,5,1]),
(1229,#v[0,3,2,6,5,4,1]),
(1234,#v[0,3,2,6,4,5,1]),
(1327,#v[0,2,3,6,5,4,1]),
(1250,#v[1,4,2,3,5,6,0]),
(1263,#v[2,0,4,6,5,3,1]),
(1153,#v[3,5,1,4,2,6,0]),
(1264,#v[2,0,4,6,5,3,1]),
(1231,#v[5,6,3,1,2,4,0]),
(1370,#v[4,1,3,2,5,6,0]),
(1257,#v[0,2,3,6,5,4,1]),
(1259,#v[0,2,3,6,5,4,1]),
(1331,#v[2,1,4,6,5,3,0]),
(1304,#v[3,6,5,1,4,2,0]),
(1072,#v[3,1,5,6,4,0,2]),
(1313,#v[3,0,5,6,4,2,1]),
(1201,#v[2,5,6,4,1,3,0]),
(1311,#v[3,0,4,6,5,2,1]),
(1308,#v[5,6,4,0,3,2,1]),
(1316,#v[3,0,5,6,4,2,1]),
(1232,#v[5,6,4,1,2,3,0]),
(1409,#v[3,0,5,1,4,6,2]),
(1323,#v[0,1,3,6,5,4,2]),
(1256,#v[0,2,3,6,4,5,1]),
(1342,#v[2,1,5,4,3,6,0]),
(1252,#v[3,4,5,1,2,6,0]),
(1354,#v[2,1,4,3,5,6,0]),
(1299,#v[2,0,6,3,5,4,1]),
(1205,#v[2,4,6,3,1,5,0]),
(1317,#v[2,1,6,4,3,5,0]),
(1244,#v[3,4,6,1,2,5,0]),
(1410,#v[3,0,5,1,4,6,2]),
(1364,#v[4,2,5,1,3,6,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 212) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 212 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent212
