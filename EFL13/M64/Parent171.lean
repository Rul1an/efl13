module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent171
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,22),(2,4),(3,5),(4,8),(5,32),(6,32),(7,32),(8,25),(9,0),(10,0),(11,16),(12,3)]
private theorem fromParent : baseCells (EFL66.models 171) = concreteCells := by decide +kernel
private def links : List Link := [
(475,#v[1,2,0,4,6,5,3]),
(926,#v[0,2,1,3,6,5,4]),
(410,#v[4,6,1,3,2,5,0]),
(487,#v[0,1,6,5,3,4,2]),
(829,#v[0,1,6,4,3,5,2]),
(490,#v[0,1,6,4,3,5,2]),
(777,#v[0,1,2,3,6,5,4]),
(273,#v[0,1,2,3,6,5,4]),
(1300,#v[0,1,2,3,6,5,4]),
(776,#v[0,1,2,3,6,5,4]),
(571,#v[1,2,4,0,6,5,3]),
(1007,#v[0,2,3,1,6,5,4]),
(813,#v[0,1,3,2,6,5,4]),
(1312,#v[0,1,3,2,6,5,4]),
(451,#v[0,1,2,3,6,5,4]),
(944,#v[0,1,2,3,6,5,4]),
(450,#v[0,1,2,3,6,5,4]),
(410,#v[6,2,4,0,3,5,1]),
(571,#v[2,1,0,4,6,5,3]),
(923,#v[0,1,2,3,6,5,4]),
(394,#v[0,1,2,3,6,5,4]),
(395,#v[2,6,0,5,3,4,1]),
(1007,#v[2,0,1,3,6,5,4]),
(1372,#v[0,1,2,3,6,5,4]),
(922,#v[0,1,2,3,6,5,4]),
(776,#v[1,6,0,4,3,5,2]),
(448,#v[2,6,0,4,3,5,1]),
(475,#v[2,1,4,0,6,5,3]),
(926,#v[2,0,3,1,6,5,4]),
(410,#v[6,4,3,1,2,5,0]),
(777,#v[1,0,3,2,6,5,4]),
(273,#v[1,0,3,2,6,5,4]),
(1300,#v[1,0,3,2,6,5,4]),
(776,#v[1,0,3,2,6,5,4]),
(923,#v[1,0,3,2,6,5,4]),
(394,#v[1,0,3,2,6,5,4]),
(395,#v[6,2,5,0,3,4,1]),
(1372,#v[1,0,3,2,6,5,4]),
(922,#v[1,0,3,2,6,5,4]),
(776,#v[6,1,4,0,3,5,2]),
(448,#v[6,2,4,0,3,5,1]),
(813,#v[1,0,2,3,6,5,4]),
(1297,#v[0,1,2,3,6,4,5]),
(758,#v[0,1,2,3,6,4,5]),
(596,#v[1,2,0,3,6,5,4]),
(478,#v[6,2,5,4,1,3,0]),
(1312,#v[1,0,2,3,6,5,4]),
(1296,#v[0,1,2,3,6,4,5]),
(1081,#v[1,2,0,3,6,5,4]),
(595,#v[6,1,4,0,2,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 171) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 171 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent171
