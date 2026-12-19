module
public import EFL13.M64.SevenTargets
@[expose] public section
namespace EFL64Geometry.Parent067
open EFL64Geometry
private def concreteCells : List (Point × Mask) := [(0,18),(1,20),(2,5),(3,14),(4,40),(5,0),(6,3),(7,16),(8,32),(9,0),(10,9),(11,0),(12,32)]
private theorem fromParent : baseCells (EFL66.models 67) = concreteCells := by decide +kernel
private def links : List Link := [
(123,#v[0,2,6,1,5,4,3]),
(395,#v[0,2,6,1,5,4,3]),
(124,#v[0,2,6,1,5,4,3]),
(530,#v[2,6,0,1,3,5,4]),
(522,#v[2,6,1,0,4,3,5]),
(1001,#v[2,6,0,1,3,4,5]),
(399,#v[0,2,1,6,4,5,3]),
(126,#v[0,2,1,6,4,5,3]),
(530,#v[2,0,6,1,3,5,4]),
(123,#v[0,6,2,1,5,4,3]),
(395,#v[0,6,2,1,5,4,3]),
(522,#v[2,1,6,0,4,3,5]),
(1001,#v[2,0,6,1,3,4,5]),
(399,#v[0,1,2,6,4,5,3]),
(124,#v[0,6,2,1,5,4,3]),
(126,#v[0,1,2,6,4,5,3]),
(400,#v[0,1,6,2,4,5,3]),
(129,#v[0,1,6,2,4,5,3]),
(409,#v[0,1,6,2,4,5,3]),
(398,#v[0,2,6,1,5,4,3]),
(894,#v[0,2,6,1,5,4,3]),
(125,#v[0,2,6,1,5,4,3]),
(381,#v[4,1,2,6,0,5,3]),
(419,#v[0,1,2,3,4,5,6]),
(932,#v[0,1,2,3,4,5,6]),
(99,#v[4,1,2,6,0,5,3]),
(400,#v[0,6,1,2,4,5,3]),
(544,#v[3,0,1,6,2,5,4]),
(975,#v[3,0,1,6,2,4,5]),
(129,#v[0,6,1,2,4,5,3]),
(409,#v[0,6,1,2,4,5,3]),
(398,#v[0,6,2,1,5,4,3]),
(894,#v[0,6,2,1,5,4,3]),
(549,#v[3,0,1,6,2,5,4]),
(1019,#v[3,0,1,6,2,5,4]),
(545,#v[3,0,1,6,2,5,4]),
(976,#v[3,0,1,6,2,5,4]),
(512,#v[2,0,1,6,3,5,4]),
(993,#v[2,0,1,6,3,5,4]),
(1394,#v[3,0,1,6,2,5,4]),
(125,#v[0,6,2,1,5,4,3]),
(185,#v[3,0,1,6,2,5,4])]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem table : extensionsFrom (EFL66.models 67) concreteCells = links.map linkCode := by decide +kernel
private theorem usable : ∀ l ∈ links, ∀ b : Anchor, ∃ a : Anchor, l.2[a] = b := by decide +kernel
theorem covered : ParentCoverage 67 := by
  intro T ts ok
  have h := observed_mem_extensions ts ok
  rw [extensions,fromParent,table] at h
  obtain ⟨l,hl,e⟩ := List.mem_map.mp h
  exact ⟨l,usable l hl,e.symm⟩
end EFL64Geometry.Parent067
