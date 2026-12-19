module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent175
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,16),(2,16),(3,22),(4,0),(5,32),(6,4),(7,0),(8,32),(9,5),(10,3),(11,41),(12,8)]
private theorem fromParent : baseCells (EFL66.models 175) = concreteCells := by decide +kernel
private def links : List Link := [
(760,#v[0,1,2,3,6,4,5]),
(272,#v[0,1,2,5,6,3,4]),
(268,#v[4,6,1,3,2,5,0]),
(486,#v[0,1,6,4,3,5,2]),
(774,#v[0,1,2,5,6,3,4]),
(1015,#v[2,1,0,4,6,5,3]),
(1299,#v[0,1,2,3,6,4,5]),
(828,#v[0,1,2,3,4,5,6]),
(575,#v[2,1,0,5,6,4,3]),
(486,#v[1,0,4,6,5,3,2]),
(812,#v[1,0,2,3,6,4,5]),
(1010,#v[2,0,1,3,6,5,4]),
(1311,#v[1,0,2,3,6,4,5]),
(774,#v[1,0,5,2,3,6,4]),
(664,#v[0,6,1,5,3,4,2]),
(805,#v[1,0,2,3,6,4,5]),
(1014,#v[1,2,4,0,5,6,3]),
(574,#v[2,1,0,4,6,5,3]),
(272,#v[1,0,5,2,3,6,4]),
(509,#v[6,1,5,4,3,2,0]),
(574,#v[1,2,4,0,5,6,3]),
(390,#v[2,6,0,5,3,4,1]),
(534,#v[2,0,1,3,6,5,4]),
(576,#v[1,2,4,0,5,6,3]),
(575,#v[1,2,5,0,4,6,3]),
(456,#v[6,2,5,1,3,4,0]),
(805,#v[0,1,3,2,4,6,5]),
(1315,#v[0,1,3,2,4,6,5]),
(756,#v[0,1,2,3,4,5,6]),
(1012,#v[0,2,3,1,5,6,4]),
(534,#v[0,2,3,1,5,6,4]),
(1014,#v[2,1,0,4,6,5,3]),
(1311,#v[0,1,3,2,4,6,5]),
(760,#v[1,0,3,2,4,6,5]),
(664,#v[6,0,5,1,4,3,2]),
(1010,#v[0,2,3,1,5,6,4]),
(1410,#v[2,0,1,3,6,5,4]),
(713,#v[1,6,0,5,3,4,2]),
(1012,#v[2,0,1,3,6,5,4]),
(1037,#v[2,0,1,3,6,5,4]),
(1299,#v[1,0,3,2,4,6,5]),
(1402,#v[0,1,2,3,4,5,6]),
(1315,#v[1,0,2,3,6,4,5]),
(1410,#v[0,2,3,1,5,6,4]),
(1015,#v[1,2,4,0,5,6,3]),
(713,#v[6,1,5,0,4,3,2]),
(456,#v[2,6,1,5,4,3,0]),
(576,#v[2,1,0,4,6,5,3]),
(268,#v[6,4,3,1,5,2,0]),
(390,#v[6,2,5,0,4,3,1]),
(464,#v[6,2,3,1,5,4,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 175) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 175 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent175
