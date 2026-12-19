module
public import EFL13.M33Three.QuadNineList
@[expose] public section
namespace EFL13M33Three.QuadNine
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem rowsOne : (allRows 1).length = 36 := by decide +kernel
theorem rowsTwo : (allRows 2).length = 378 := by decide +kernel
theorem rowsFour : (allRows 4).length = 945 := by decide +kernel
end EFL13M33Three.QuadNine
