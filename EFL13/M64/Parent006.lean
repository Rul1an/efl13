module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent006
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,16),(2,6),(3,16),(4,3),(5,20),(6,0),(7,32),(8,32),(9,40),(10,5),(11,9),(12,0)]
private theorem fromParent : baseCells (EFL66.models 6) = concreteCells := by decide +kernel
private def links : List Link := [
(883,#v[0,1,2,3,4,5,6]),
(338,#v[0,1,2,3,4,5,6]),
(442,#v[0,1,3,2,5,4,6]),
(877,#v[0,1,2,3,4,5,6]),
(330,#v[0,1,2,3,4,5,6]),
(875,#v[0,1,2,3,4,5,6]),
(942,#v[0,1,3,2,5,4,6]),
(1354,#v[0,1,2,3,4,5,6]),
(442,#v[1,0,2,3,4,5,6]),
(875,#v[0,1,3,2,5,4,6]),
(338,#v[0,1,3,2,5,4,6]),
(330,#v[0,1,3,2,5,4,6]),
(442,#v[1,0,3,2,5,4,6]),
(1020,#v[0,1,3,2,5,4,6]),
(547,#v[0,1,2,3,4,5,6]),
(540,#v[0,1,3,2,5,4,6]),
(872,#v[0,1,2,3,4,5,6]),
(866,#v[0,1,3,2,5,4,6]),
(875,#v[1,0,3,2,5,4,6]),
(883,#v[1,0,2,3,4,5,6]),
(1348,#v[0,1,3,2,6,4,5]),
(338,#v[1,0,3,2,5,4,6]),
(338,#v[1,0,2,3,4,5,6]),
(330,#v[1,0,3,2,5,4,6]),
(883,#v[0,1,3,2,5,4,6]),
(877,#v[0,1,3,2,5,4,6]),
(942,#v[0,1,2,3,4,5,6]),
(1354,#v[0,1,3,2,5,4,6]),
(442,#v[0,1,2,3,4,5,6]),
(1018,#v[0,1,3,2,5,4,6]),
(540,#v[0,1,2,3,4,5,6]),
(538,#v[0,1,2,3,4,5,6]),
(1020,#v[0,1,2,3,4,5,6]),
(1018,#v[0,1,2,3,4,5,6]),
(1416,#v[0,1,2,3,4,5,6]),
(866,#v[0,1,2,3,4,5,6]),
(862,#v[0,1,2,3,4,5,6]),
(877,#v[1,0,2,3,4,5,6]),
(1347,#v[0,1,3,2,6,4,5]),
(330,#v[1,0,2,3,4,5,6]),
(883,#v[1,0,3,2,5,4,6]),
(875,#v[1,0,2,3,4,5,6]),
(1348,#v[0,1,2,3,4,6,5]),
(877,#v[1,0,3,2,5,4,6]),
(1347,#v[0,1,2,3,4,6,5]),
(1354,#v[1,0,3,2,5,4,6]),
(1354,#v[1,0,2,3,4,5,6])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 6) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 6 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent006
