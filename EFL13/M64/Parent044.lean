module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent044
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,6),(1,9),(2,0),(3,3),(4,16),(5,5),(6,32),(7,32),(8,32),(9,4),(10,26),(11,16),(12,8)]
private theorem fromParent : baseCells (EFL66.models 44) = concreteCells := by decide +kernel
private def links : List Link := [
(1300,#v[0,1,2,3,4,5,6]),
(776,#v[0,1,2,3,4,5,6]),
(761,#v[0,1,2,3,4,5,6]),
(1291,#v[0,1,3,2,6,5,4]),
(1272,#v[0,1,2,3,4,5,6]),
(1371,#v[0,2,3,1,6,5,4]),
(743,#v[0,1,2,3,4,5,6]),
(779,#v[4,6,3,1,2,5,0]),
(952,#v[1,2,4,0,6,5,3]),
(1243,#v[0,1,2,6,4,5,3]),
(1242,#v[0,1,2,6,4,5,3]),
(1332,#v[1,2,0,6,4,5,3]),
(711,#v[0,1,2,6,4,5,3]),
(886,#v[1,2,0,6,4,5,3]),
(877,#v[1,2,0,6,4,5,3]),
(1391,#v[0,1,2,3,4,5,6]),
(1382,#v[0,1,2,3,4,5,6]),
(1218,#v[0,6,2,3,4,5,1]),
(1265,#v[1,6,4,0,3,5,2]),
(1318,#v[1,0,3,2,6,5,4]),
(1232,#v[0,1,2,3,6,4,5]),
(1340,#v[0,1,2,3,6,5,4]),
(1363,#v[0,1,3,2,6,5,4]),
(1311,#v[0,1,2,3,4,5,6]),
(1312,#v[0,1,2,3,4,5,6]),
(1413,#v[2,0,3,1,6,5,4]),
(1341,#v[0,1,2,3,6,5,4]),
(1229,#v[0,1,2,3,4,5,6]),
(1364,#v[0,1,3,2,6,5,4]),
(1336,#v[0,2,1,3,6,5,4]),
(1356,#v[0,1,2,3,6,5,4]),
(966,#v[0,1,2,3,4,5,6]),
(1008,#v[0,6,2,3,4,5,1]),
(922,#v[2,6,4,0,3,5,1]),
(1001,#v[0,6,2,3,5,4,1]),
(894,#v[2,6,5,0,3,4,1]),
(1023,#v[0,6,3,2,4,5,1]),
(811,#v[0,1,2,3,4,5,6]),
(1017,#v[1,4,6,2,3,5,0]),
(854,#v[0,1,2,3,6,5,4]),
(900,#v[0,1,3,2,6,5,4]),
(889,#v[0,1,2,3,6,5,4]),
(803,#v[0,1,2,3,4,5,6]),
(1038,#v[2,1,4,0,6,5,3]),
(881,#v[1,2,0,4,6,5,3]),
(890,#v[0,1,2,3,6,5,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 44) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 44 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent044
