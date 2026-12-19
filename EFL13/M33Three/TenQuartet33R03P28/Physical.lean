module
public import EFL13.Quick.TenPalette
public import EFL13.M33Three.TenQuartet33R03P28.MinimalRows
public import EFL13.M33Three.QuartetRestricted

@[expose] public section
namespace EFL13M33Three.TenQuartet33R03P28
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Triangle.Packed.Least
open EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 6 5 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 28) (decoded [7, 385, 1538, 3073, 6146])) (decoded [100, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 2564, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376]) := by
  rw [← coverage,show insert (line 28) (decoded [7, 385, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenQuartet33R03P28
