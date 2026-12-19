module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent144
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,10),(1,12),(2,32),(3,16),(4,0),(5,5),(6,16),(7,8),(8,1),(9,54),(10,0),(11,3),(12,32)]
private theorem fromParent : baseCells (EFL66.models 144) = concreteCells := by decide +kernel
private def links : List Link := [
(230,#v[5,6,4,1,2,3,0]),
(591,#v[0,2,1,3,4,5,6]),
(212,#v[0,1,2,3,4,5,6]),
(428,#v[0,2,3,6,5,4,1]),
(591,#v[0,2,1,3,5,4,6]),
(212,#v[0,1,2,3,5,4,6]),
(428,#v[0,2,3,6,4,5,1]),
(594,#v[0,1,2,3,4,5,6]),
(784,#v[0,1,3,6,4,5,2]),
(1078,#v[0,2,1,3,4,5,6]),
(230,#v[5,4,6,1,2,3,0]),
(591,#v[0,1,2,3,4,5,6]),
(428,#v[0,3,2,6,5,4,1]),
(212,#v[0,2,1,3,4,5,6]),
(591,#v[0,1,2,3,5,4,6]),
(428,#v[0,3,2,6,4,5,1]),
(212,#v[0,2,1,3,5,4,6]),
(784,#v[0,3,1,6,4,5,2]),
(1078,#v[0,1,2,3,4,5,6]),
(594,#v[0,2,1,3,4,5,6]),
(590,#v[0,1,2,3,6,4,5]),
(230,#v[1,4,6,5,2,3,0]),
(418,#v[4,1,2,0,6,5,3]),
(418,#v[0,1,2,4,6,5,3]),
(230,#v[1,6,4,5,2,3,0]),
(591,#v[3,1,2,0,4,5,6]),
(904,#v[4,1,2,0,5,6,3]),
(904,#v[0,1,2,4,5,6,3]),
(1077,#v[0,1,2,3,4,6,5]),
(591,#v[3,2,1,0,4,5,6]),
(428,#v[6,3,2,0,5,4,1]),
(435,#v[0,2,3,4,6,5,1]),
(428,#v[6,2,3,0,5,4,1]),
(591,#v[3,1,2,0,5,4,6]),
(904,#v[4,1,2,0,6,5,3]),
(904,#v[0,1,2,4,6,5,3]),
(1077,#v[0,1,2,3,6,4,5]),
(591,#v[3,2,1,0,5,4,6]),
(428,#v[6,3,2,0,4,5,1]),
(435,#v[0,2,3,4,5,6,1]),
(428,#v[6,2,3,0,4,5,1]),
(784,#v[6,3,1,0,4,5,2]),
(1078,#v[3,1,2,0,4,5,6]),
(916,#v[0,1,2,4,6,5,3]),
(903,#v[4,1,2,0,6,5,3]),
(1358,#v[4,1,2,0,6,5,3]),
(784,#v[6,1,3,0,4,5,2]),
(903,#v[0,1,2,4,6,5,3]),
(1358,#v[0,1,2,4,6,5,3]),
(1076,#v[0,1,2,3,6,4,5]),
(1078,#v[3,2,1,0,4,5,6]),
(432,#v[0,1,2,4,6,5,3])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 144) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 144 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent144
