module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent200
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,14),(2,32),(3,2),(4,0),(5,3),(6,32),(7,4),(8,16),(9,16),(10,25),(11,32),(12,8)]
private theorem fromParent : baseCells (EFL66.models 200) = concreteCells := by decide +kernel
private def links : List Link := [
(924,#v[2,0,6,3,5,4,1]),
(1207,#v[0,1,6,3,5,4,2]),
(985,#v[1,4,6,5,2,3,0]),
(953,#v[2,4,6,1,5,3,0]),
(1300,#v[1,0,6,3,4,5,2]),
(926,#v[2,0,6,3,4,5,1]),
(943,#v[2,0,6,3,4,5,1]),
(1208,#v[0,1,6,3,4,5,2]),
(1081,#v[1,0,6,2,4,5,3]),
(776,#v[6,4,3,1,2,5,0]),
(1110,#v[0,1,2,6,3,5,4]),
(677,#v[0,2,3,6,1,5,4]),
(1214,#v[0,2,3,6,1,5,4]),
(1313,#v[1,0,2,6,4,5,3]),
(1018,#v[3,0,1,6,5,4,2]),
(823,#v[1,0,2,6,4,5,3]),
(816,#v[1,0,2,6,5,4,3]),
(817,#v[1,0,2,6,4,5,3]),
(1207,#v[0,6,1,3,5,4,2]),
(1313,#v[1,2,0,6,4,5,3]),
(1163,#v[0,1,2,6,3,5,4]),
(1154,#v[0,1,2,6,5,4,3]),
(1103,#v[0,1,2,6,3,4,5]),
(924,#v[2,6,0,3,5,4,1]),
(985,#v[1,6,4,5,2,3,0]),
(953,#v[2,6,4,1,5,3,0]),
(823,#v[1,2,0,6,4,5,3]),
(816,#v[1,2,0,6,5,4,3]),
(817,#v[1,2,0,6,4,5,3]),
(635,#v[0,1,2,6,3,5,4]),
(1405,#v[2,0,1,6,4,5,3]),
(1301,#v[0,1,2,6,3,5,4]),
(1312,#v[1,0,2,6,4,5,3]),
(1265,#v[0,1,2,6,3,5,4]),
(1028,#v[3,0,1,6,4,5,2]),
(1022,#v[2,0,1,6,4,5,3]),
(1023,#v[2,0,1,6,4,5,3]),
(779,#v[0,1,2,6,3,5,4]),
(1300,#v[1,6,0,3,4,5,2]),
(1208,#v[0,6,1,3,4,5,2]),
(1081,#v[1,6,0,2,4,5,3]),
(1301,#v[0,2,1,6,3,5,4]),
(1312,#v[1,2,0,6,4,5,3]),
(1265,#v[0,2,1,6,3,5,4]),
(1161,#v[0,1,2,6,3,5,4]),
(926,#v[2,6,0,3,4,5,1]),
(943,#v[2,6,0,3,4,5,1]),
(776,#v[6,3,4,1,2,5,0]),
(779,#v[0,2,1,6,3,5,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 200) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 200 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent200
