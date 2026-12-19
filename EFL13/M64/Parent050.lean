module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent050
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,6),(1,8),(2,16),(3,16),(4,50),(5,0),(6,8),(7,5),(8,32),(9,3),(10,4),(11,9),(12,32)]
private theorem fromParent : baseCells (EFL66.models 50) = concreteCells := by decide +kernel
private def links : List Link := [
(718,#v[0,1,2,3,5,4,6]),
(1274,#v[0,1,2,3,4,5,6]),
(718,#v[0,1,2,3,4,5,6]),
(1255,#v[0,1,2,3,5,4,6]),
(635,#v[4,6,3,5,1,2,0]),
(713,#v[0,1,2,3,5,4,6]),
(1255,#v[0,1,2,3,4,5,6]),
(1262,#v[0,1,2,3,4,5,6]),
(713,#v[0,1,2,3,4,5,6]),
(1231,#v[0,1,2,3,6,4,5]),
(970,#v[1,4,6,2,3,5,0]),
(689,#v[0,1,2,3,6,4,5]),
(958,#v[1,6,4,2,3,5,0]),
(851,#v[0,2,1,3,6,5,4]),
(1238,#v[0,1,2,3,6,5,4]),
(801,#v[0,1,2,3,4,5,6]),
(879,#v[1,2,0,4,6,5,3]),
(1314,#v[0,1,2,3,4,5,6]),
(1231,#v[0,1,2,3,4,6,5]),
(1180,#v[0,6,3,1,4,5,2]),
(1334,#v[0,2,1,3,6,5,4]),
(970,#v[1,4,6,2,5,3,0]),
(958,#v[1,6,4,2,5,3,0]),
(851,#v[0,2,1,3,5,6,4]),
(975,#v[0,6,3,2,4,5,1]),
(1308,#v[0,1,2,3,5,4,6]),
(1241,#v[1,0,2,4,6,3,5]),
(1375,#v[0,1,2,3,5,4,6]),
(1342,#v[2,1,0,5,4,6,3]),
(1244,#v[0,1,2,6,4,5,3]),
(799,#v[0,1,2,3,4,5,6]),
(644,#v[3,6,5,4,1,2,0]),
(858,#v[2,0,1,5,6,3,4]),
(712,#v[0,1,2,6,4,5,3]),
(1001,#v[1,6,2,4,3,5,0]),
(930,#v[1,3,0,6,4,5,2]),
(1307,#v[0,1,2,3,4,5,6]),
(1330,#v[1,2,0,4,6,5,3]),
(1222,#v[0,1,2,3,4,5,6]),
(878,#v[1,2,0,6,4,5,3]),
(1308,#v[0,1,2,3,4,5,6]),
(1375,#v[0,1,2,3,4,5,6]),
(1342,#v[2,1,0,5,6,4,3]),
(1244,#v[0,1,2,6,5,4,3]),
(1217,#v[0,6,2,3,4,5,1]),
(1333,#v[1,2,0,6,4,5,3]),
(1001,#v[1,6,2,4,5,3,0]),
(930,#v[1,3,0,6,5,4,2])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 50) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 50 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent050
