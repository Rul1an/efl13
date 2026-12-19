module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent077
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,9),(1,14),(2,0),(3,16),(4,50),(5,4),(6,0),(7,8),(8,32),(9,5),(10,16),(11,3),(12,32)]
private theorem fromParent : baseCells (EFL66.models 77) = concreteCells := by decide +kernel
private def links : List Link := [
(773,#v[0,1,2,6,4,5,3]),
(764,#v[0,1,2,6,4,5,3]),
(921,#v[0,2,1,6,4,5,3]),
(1262,#v[0,1,2,6,4,5,3]),
(773,#v[0,1,2,6,5,4,3]),
(446,#v[1,3,0,6,4,5,2]),
(289,#v[0,1,2,6,4,5,3]),
(444,#v[0,2,1,6,4,5,3]),
(446,#v[1,3,0,6,5,4,2]),
(717,#v[0,1,2,3,5,4,6]),
(1273,#v[0,1,2,3,4,5,6]),
(717,#v[0,1,2,3,4,5,6]),
(222,#v[3,6,4,5,1,2,0]),
(681,#v[2,6,0,1,4,5,3]),
(1070,#v[2,6,0,1,3,5,4]),
(681,#v[2,6,1,0,4,5,3]),
(581,#v[5,6,3,4,1,2,0]),
(773,#v[0,1,6,2,4,5,3]),
(620,#v[0,6,1,2,4,5,3]),
(680,#v[2,6,0,1,4,5,3]),
(1069,#v[2,6,0,1,3,4,5]),
(680,#v[2,6,1,0,4,5,3]),
(764,#v[0,1,6,2,4,5,3]),
(1217,#v[2,6,0,1,4,5,3]),
(975,#v[3,6,0,1,4,5,2]),
(681,#v[2,6,0,1,5,4,3]),
(757,#v[0,6,1,2,4,5,3]),
(1217,#v[2,6,1,0,4,5,3]),
(1070,#v[2,6,0,1,5,3,4]),
(1262,#v[0,1,6,2,4,5,3]),
(1100,#v[0,6,1,2,4,5,3]),
(681,#v[2,6,1,0,5,4,3]),
(921,#v[0,2,6,1,4,5,3]),
(757,#v[0,6,2,1,4,5,3]),
(773,#v[0,1,6,2,5,4,3]),
(620,#v[0,6,1,2,5,4,3]),
(544,#v[3,6,0,1,4,5,2]),
(220,#v[5,6,3,4,1,2,0]),
(392,#v[1,6,0,3,4,5,2]),
(220,#v[5,6,4,3,1,2,0]),
(446,#v[1,3,6,0,4,5,2]),
(392,#v[1,6,3,0,4,5,2]),
(289,#v[0,1,6,2,4,5,3]),
(223,#v[0,6,1,2,4,5,3]),
(537,#v[3,6,0,1,4,5,2]),
(444,#v[0,2,6,1,4,5,3]),
(544,#v[3,6,0,1,5,4,2]),
(440,#v[0,6,1,2,4,5,3]),
(392,#v[1,6,0,3,5,4,2]),
(446,#v[1,3,6,0,5,4,2]),
(392,#v[1,6,3,0,5,4,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 77) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 77 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent077
