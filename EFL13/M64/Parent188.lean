module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent188
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,3),(1,5),(2,8),(3,16),(4,2),(5,32),(6,52),(7,1),(8,10),(9,8),(10,4),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 188) = concreteCells := by decide +kernel
private def links : List Link := [
(1182,#v[6,2,5,1,3,4,0]),
(1182,#v[6,2,5,1,4,3,0]),
(1177,#v[6,2,5,1,3,4,0]),
(1314,#v[2,6,1,3,4,5,0]),
(1156,#v[5,3,6,4,1,2,0]),
(1311,#v[2,6,1,5,3,4,0]),
(1311,#v[2,6,1,5,4,3,0]),
(1199,#v[2,4,6,1,3,5,0]),
(1227,#v[3,0,6,2,4,5,1]),
(1199,#v[2,4,6,1,5,3,0]),
(1309,#v[2,1,6,4,3,5,0]),
(1163,#v[3,4,6,5,1,2,0]),
(1216,#v[1,3,6,5,2,4,0]),
(1309,#v[2,1,6,4,5,3,0]),
(1216,#v[1,3,6,5,4,2,0]),
(1234,#v[4,1,6,2,3,5,0]),
(1137,#v[5,4,6,3,1,2,0]),
(1277,#v[0,2,3,4,5,6,1]),
(1288,#v[4,5,1,3,2,6,0]),
(1234,#v[4,1,6,2,5,3,0]),
(1238,#v[3,0,4,2,6,5,1]),
(1328,#v[2,0,4,3,6,5,1]),
(1249,#v[4,1,3,2,6,5,0]),
(1277,#v[0,2,3,4,6,5,1]),
(1288,#v[4,5,1,3,6,2,0]),
(1276,#v[0,2,3,4,6,5,1]),
(1334,#v[0,3,2,4,6,5,1]),
(1170,#v[5,3,6,4,1,2,0]),
(1339,#v[0,2,3,5,4,6,1]),
(1306,#v[4,3,1,5,2,6,0]),
(1172,#v[3,4,6,5,1,2,0]),
(1162,#v[4,3,6,5,1,2,0]),
(1220,#v[3,4,0,5,6,1,2]),
(1287,#v[0,2,3,6,4,5,1]),
(1341,#v[2,4,1,5,3,6,0]),
(1317,#v[3,4,0,5,2,6,1]),
(1339,#v[0,2,3,5,6,4,1]),
(1306,#v[4,3,1,5,6,2,0]),
(1330,#v[0,1,3,4,6,5,2]),
(1347,#v[0,2,3,4,6,5,1]),
(1287,#v[0,2,3,6,5,4,1]),
(1341,#v[2,4,1,5,6,3,0]),
(1317,#v[3,4,0,5,6,2,1]),
(1275,#v[0,2,3,6,4,5,1]),
(1333,#v[0,3,2,6,4,5,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 188) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 188 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent188
