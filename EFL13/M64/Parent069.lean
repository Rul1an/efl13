module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent069
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,14),(1,20),(2,3),(3,0),(4,32),(5,8),(6,32),(7,5),(8,48),(9,0),(10,9),(11,18),(12,0)]
private theorem fromParent : baseCells (EFL66.models 69) = concreteCells := by decide +kernel
private def links : List Link := [
(384,#v[0,1,2,3,4,5,6]),
(378,#v[0,1,2,3,4,5,6]),
(918,#v[0,1,2,3,4,5,6]),
(273,#v[0,6,1,2,4,5,3]),
(50,#v[0,6,1,2,5,4,3]),
(122,#v[0,6,2,1,4,5,3]),
(224,#v[5,3,6,4,0,1,2]),
(572,#v[2,0,6,1,3,5,4]),
(684,#v[2,0,6,1,3,4,5]),
(475,#v[1,0,2,6,3,5,4]),
(176,#v[5,3,6,4,0,2,1]),
(134,#v[0,1,2,6,4,5,3]),
(269,#v[0,6,1,2,4,5,3]),
(394,#v[0,6,2,1,4,5,3]),
(268,#v[0,6,1,2,4,5,3]),
(817,#v[1,6,0,2,3,5,4]),
(116,#v[1,6,3,0,5,4,2]),
(121,#v[0,6,2,1,4,5,3]),
(549,#v[3,0,1,6,2,4,5]),
(269,#v[0,1,6,2,4,5,3]),
(1030,#v[3,0,1,6,2,4,5]),
(548,#v[3,0,1,6,2,4,5]),
(224,#v[5,6,3,4,0,1,2]),
(394,#v[0,2,6,1,4,5,3]),
(541,#v[3,0,1,6,2,4,5]),
(1019,#v[3,0,1,6,2,4,5]),
(572,#v[2,6,0,1,3,5,4]),
(268,#v[0,1,6,2,4,5,3]),
(817,#v[1,0,6,2,3,5,4]),
(273,#v[0,1,6,2,4,5,3]),
(1025,#v[3,0,1,6,2,4,5]),
(557,#v[2,0,1,6,3,5,4]),
(1018,#v[3,0,1,6,2,4,5]),
(684,#v[2,6,0,1,3,4,5]),
(1415,#v[3,0,1,6,2,4,5]),
(475,#v[1,2,0,6,3,5,4]),
(116,#v[1,3,6,0,5,4,2]),
(176,#v[5,6,3,4,0,2,1]),
(50,#v[0,1,6,2,5,4,3]),
(134,#v[0,2,1,6,4,5,3]),
(121,#v[0,2,6,1,4,5,3]),
(122,#v[0,2,6,1,4,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 69) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 69 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent069
