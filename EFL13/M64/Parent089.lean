module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent089
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,8),(1,18),(2,5),(3,0),(4,32),(5,8),(6,3),(7,0),(8,20),(9,38),(10,9),(11,16),(12,32)]
private theorem fromParent : baseCells (EFL66.models 89) = concreteCells := by decide +kernel
private def links : List Link := [
(498,#v[0,3,6,2,5,4,1]),
(915,#v[0,2,1,3,4,6,5]),
(376,#v[0,2,1,3,4,6,5]),
(651,#v[0,3,6,1,5,4,2]),
(499,#v[0,3,6,2,5,4,1]),
(504,#v[0,3,6,2,4,5,1]),
(997,#v[2,0,1,4,3,6,5]),
(651,#v[0,6,3,1,5,4,2]),
(1408,#v[2,0,1,4,3,6,5]),
(915,#v[0,1,2,3,4,6,5]),
(904,#v[0,1,2,3,4,5,6]),
(1032,#v[2,0,1,4,3,6,5]),
(499,#v[0,6,3,2,5,4,1]),
(376,#v[0,1,2,3,4,6,5]),
(551,#v[2,0,1,4,3,6,5]),
(498,#v[0,6,3,2,5,4,1]),
(504,#v[0,6,3,2,4,5,1]),
(438,#v[4,1,2,5,0,6,3]),
(953,#v[0,1,2,3,4,5,6]),
(478,#v[0,1,6,3,5,4,2]),
(945,#v[1,2,0,4,3,6,5]),
(1374,#v[1,2,0,4,3,6,5]),
(1015,#v[2,1,0,5,3,6,4]),
(535,#v[2,1,0,5,3,6,4]),
(977,#v[3,0,1,4,2,6,5]),
(1396,#v[3,0,1,4,2,6,5]),
(952,#v[3,0,2,5,1,6,4]),
(425,#v[6,3,2,5,0,4,1]),
(977,#v[3,1,0,4,2,6,5]),
(1404,#v[2,0,1,4,3,6,5]),
(945,#v[1,0,2,4,3,6,5]),
(994,#v[2,0,1,4,3,6,5]),
(1020,#v[2,0,1,4,3,6,5]),
(1396,#v[3,1,0,4,2,6,5]),
(953,#v[0,2,1,3,4,5,6]),
(952,#v[3,2,0,5,1,6,4]),
(1374,#v[1,0,2,4,3,6,5]),
(1358,#v[0,1,2,3,4,6,5]),
(1406,#v[2,0,1,4,3,6,5]),
(1416,#v[2,0,1,4,3,6,5]),
(1015,#v[2,0,1,5,3,6,4]),
(895,#v[0,1,2,3,4,5,6]),
(918,#v[4,1,2,5,0,6,3]),
(1031,#v[3,0,1,5,2,6,4]),
(478,#v[0,6,1,3,5,4,2]),
(425,#v[6,2,3,5,0,4,1]),
(535,#v[2,0,1,5,3,6,4]),
(563,#v[3,0,1,5,2,6,4]),
(437,#v[4,1,2,5,0,6,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 89) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 89 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent089
