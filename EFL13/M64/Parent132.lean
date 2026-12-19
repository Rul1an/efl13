module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent132
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,5),(1,8),(2,3),(3,0),(4,9),(5,16),(6,4),(7,2),(8,32),(9,8),(10,32),(11,16),(12,54)]
private theorem fromParent : baseCells (EFL66.models 132) = concreteCells := by decide +kernel
private def links : List Link := [
(1179,#v[0,3,6,1,4,5,2]),
(957,#v[0,3,6,2,4,5,1]),
(992,#v[0,2,6,3,4,5,1]),
(957,#v[0,3,6,2,5,4,1]),
(1211,#v[0,2,6,3,4,5,1]),
(1307,#v[0,1,6,3,4,5,2]),
(1211,#v[0,2,6,3,5,4,1]),
(1000,#v[1,2,6,4,3,5,0]),
(987,#v[1,4,6,5,2,3,0]),
(1000,#v[1,2,6,4,5,3,0]),
(1179,#v[0,6,3,1,4,5,2]),
(957,#v[0,6,3,2,4,5,1]),
(992,#v[0,6,2,3,4,5,1]),
(957,#v[0,6,3,2,5,4,1]),
(1127,#v[0,2,3,1,6,5,4]),
(1276,#v[0,3,1,2,6,5,4]),
(1276,#v[0,1,3,2,6,5,4]),
(1127,#v[0,2,3,1,5,6,4]),
(1126,#v[0,2,3,1,6,5,4]),
(746,#v[4,6,1,2,3,5,0]),
(746,#v[4,1,6,2,3,5,0]),
(611,#v[4,6,5,1,2,3,0]),
(916,#v[0,1,2,3,6,5,4]),
(746,#v[4,6,1,2,5,3,0]),
(746,#v[4,1,6,2,5,3,0]),
(1211,#v[0,6,2,3,4,5,1]),
(1307,#v[0,6,1,3,4,5,2]),
(1211,#v[0,6,2,3,5,4,1]),
(1000,#v[1,6,2,4,3,5,0]),
(987,#v[1,6,4,5,2,3,0]),
(1000,#v[1,6,2,4,5,3,0]),
(1215,#v[0,2,3,6,4,5,1]),
(1315,#v[0,3,1,6,4,5,2]),
(1315,#v[0,1,3,6,4,5,2]),
(1215,#v[0,2,3,6,5,4,1]),
(1098,#v[0,1,2,3,4,5,6]),
(1256,#v[0,2,1,3,6,5,4]),
(1256,#v[0,1,2,3,6,5,4]),
(1096,#v[0,1,2,3,6,4,5]),
(1358,#v[0,1,2,3,6,5,4]),
(1256,#v[0,2,1,3,5,6,4]),
(1256,#v[0,1,2,3,5,6,4]),
(1012,#v[0,3,2,6,4,5,1]),
(1012,#v[0,2,3,6,4,5,1]),
(989,#v[0,2,3,6,4,5,1]),
(1026,#v[0,2,3,6,4,5,1]),
(1012,#v[0,3,2,6,5,4,1]),
(1012,#v[0,2,3,6,5,4,1]),
(918,#v[4,1,2,5,3,6,0]),
(752,#v[4,6,1,5,2,3,0]),
(752,#v[4,1,6,5,2,3,0]),
(918,#v[4,1,2,5,6,3,0])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 132) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 132 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent132
