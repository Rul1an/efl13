module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent032
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,16),(2,6),(3,44),(4,32),(5,32),(6,18),(7,0),(8,8),(9,5),(10,16),(11,3),(12,0)]
private theorem fromParent : baseCells (EFL66.models 32) = concreteCells := by decide +kernel
private def links : List Link := [
(400,#v[0,1,2,3,4,5,6]),
(362,#v[0,1,2,6,4,5,3]),
(848,#v[1,0,2,6,3,5,4]),
(395,#v[0,1,2,3,4,5,6]),
(924,#v[0,1,2,3,4,5,6]),
(363,#v[0,2,1,6,5,4,3]),
(856,#v[0,2,1,6,5,4,3]),
(855,#v[0,2,1,6,5,4,3]),
(1323,#v[1,0,2,6,3,5,4]),
(493,#v[4,1,6,5,2,3,0]),
(910,#v[0,1,2,3,4,5,6]),
(504,#v[4,1,6,3,2,5,0]),
(844,#v[1,0,2,4,3,6,5]),
(517,#v[0,1,2,3,4,5,6]),
(847,#v[0,2,1,3,4,6,5]),
(340,#v[0,2,1,3,4,6,5]),
(457,#v[0,1,2,3,4,5,6]),
(523,#v[0,1,2,3,4,5,6]),
(885,#v[0,2,1,3,4,6,5]),
(947,#v[0,1,2,3,4,5,6]),
(1010,#v[0,1,2,3,4,5,6]),
(1341,#v[0,2,1,3,4,6,5]),
(531,#v[1,4,6,2,3,5,0]),
(578,#v[2,3,0,1,5,6,4]),
(902,#v[0,1,2,3,4,5,6]),
(293,#v[4,3,6,1,5,2,0]),
(937,#v[0,3,2,1,5,6,4]),
(1367,#v[0,1,2,3,4,5,6]),
(834,#v[0,1,2,3,4,5,6]),
(1000,#v[0,1,2,3,4,5,6]),
(1330,#v[0,1,2,3,4,6,5]),
(836,#v[0,2,1,3,4,6,5]),
(416,#v[0,3,1,2,5,6,4]),
(456,#v[0,1,2,3,4,5,6]),
(875,#v[0,2,1,3,4,6,5]),
(945,#v[0,1,2,3,4,5,6]),
(1002,#v[0,1,2,3,4,5,6]),
(1331,#v[0,2,1,3,4,6,5]),
(394,#v[2,4,6,0,5,3,1]),
(533,#v[1,6,4,2,5,3,0]),
(930,#v[0,3,1,2,5,6,4]),
(946,#v[0,1,2,3,4,5,6]),
(1333,#v[0,2,1,3,4,6,5]),
(464,#v[0,3,6,1,5,4,2]),
(817,#v[0,3,6,1,5,4,2]),
(1038,#v[2,3,0,1,5,6,4]),
(1354,#v[0,2,1,3,4,6,5]),
(1374,#v[0,1,2,3,4,5,6]),
(1410,#v[0,1,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 32) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 32 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent032
