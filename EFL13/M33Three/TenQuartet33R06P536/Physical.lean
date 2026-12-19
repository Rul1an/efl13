module
public import EFL13.Quick.TenPalette
public import EFL13.M33Three.TenQuartet33R06P536.MinimalRows
public import EFL13.M33Three.QuartetRestricted

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Triangle.Packed.Least
open EFL13RankSixCatalogue EFL13M33Stars Outside TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 9 7 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 536) (decoded [7, 1537, 3074, 4610, 6145])) (decoded [44, 52, 76, 84, 100, 104, 112, 140, 148, 164, 168, 176, 196, 200, 208, 224, 268, 276, 292, 296, 304, 324, 328, 336, 352, 388, 392, 400, 416, 448, 548, 580, 608, 644, 672, 704, 772, 800, 832, 896, 1036, 1044, 1060, 1064, 1072, 1092, 1096, 1104, 1120, 1156, 1160, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 1408, 2060, 2068, 2084, 2088, 2096, 2116, 2120, 2128, 2144, 2180, 2184, 2192, 2208, 2240, 2308, 2312, 2320, 2336, 2368, 2432, 2564, 2592, 2624, 2688, 2816, 4108, 4116, 4132, 4136, 4144, 4164, 4168, 4176, 4192, 4228, 4232, 4240, 4256, 4288, 4356, 4360, 4368, 4384, 4416, 4480, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← coverage,show insert (line 536) (decoded [7, 1537, 3074, 4610, 6145])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenQuartet33R06P536
