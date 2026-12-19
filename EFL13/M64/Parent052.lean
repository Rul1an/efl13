module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent052
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,6),(1,9),(2,0),(3,16),(4,8),(5,16),(6,3),(7,58),(8,32),(9,32),(10,0),(11,5),(12,4)]
private theorem fromParent : baseCells (EFL66.models 52) = concreteCells := by decide +kernel
private def links : List Link := [
(764,#v[0,1,2,3,4,5,6]),
(251,#v[0,1,2,3,5,4,6]),
(251,#v[0,1,2,3,4,5,6]),
(719,#v[0,1,2,3,5,4,6]),
(784,#v[0,1,2,3,4,5,6]),
(719,#v[0,1,2,3,4,5,6]),
(1275,#v[0,1,2,3,4,5,6]),
(275,#v[0,1,2,3,5,4,6]),
(245,#v[0,1,2,3,4,5,6]),
(275,#v[0,1,2,3,4,5,6]),
(692,#v[0,1,2,6,4,5,3]),
(692,#v[0,1,2,6,5,4,3]),
(1222,#v[0,1,2,6,4,5,3]),
(833,#v[1,2,0,6,4,5,3]),
(240,#v[0,1,2,6,4,5,3]),
(411,#v[1,3,0,6,4,5,2]),
(411,#v[1,3,0,6,5,4,2]),
(700,#v[0,1,2,3,6,5,4]),
(956,#v[0,1,2,3,5,4,6]),
(687,#v[0,1,2,3,6,4,5]),
(1229,#v[0,1,2,3,6,4,5]),
(805,#v[0,1,2,3,5,4,6]),
(844,#v[1,2,0,4,5,6,3]),
(801,#v[0,6,3,1,4,5,2]),
(700,#v[0,1,2,3,5,6,4]),
(1248,#v[0,1,2,3,6,5,4]),
(819,#v[0,3,6,1,4,5,2]),
(879,#v[0,2,1,3,6,5,4]),
(956,#v[0,1,2,3,4,5,6]),
(1383,#v[0,1,2,3,4,5,6]),
(680,#v[0,6,2,3,4,5,1]),
(1226,#v[0,1,2,3,6,4,5]),
(800,#v[0,1,2,3,4,5,6]),
(837,#v[0,2,1,3,6,5,4]),
(1229,#v[0,1,2,3,4,6,5]),
(805,#v[0,1,2,3,4,5,6]),
(844,#v[1,2,0,4,6,5,3]),
(1315,#v[0,1,2,3,4,5,6]),
(1330,#v[0,2,1,3,6,5,4]),
(517,#v[1,6,4,2,3,5,0]),
(238,#v[0,1,2,3,6,5,4]),
(534,#v[1,4,6,2,3,5,0]),
(352,#v[1,2,0,4,5,6,3]),
(492,#v[0,1,2,3,4,5,6]),
(516,#v[0,6,2,3,4,5,1]),
(296,#v[0,1,2,3,4,5,6]),
(332,#v[1,2,0,4,6,5,3]),
(517,#v[1,6,4,2,5,3,0]),
(537,#v[0,6,3,2,4,5,1]),
(534,#v[1,4,6,2,5,3,0]),
(352,#v[1,2,0,4,6,5,3]),
(516,#v[0,6,2,3,5,4,1])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 52) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 52 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent052
