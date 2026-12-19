module
public import EFL13.M33Three.DoubleSix.Data
@[expose] public section
namespace EFL13M33Three.DoubleSix
open EFL13M33Three.TenTwo
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def linkss6_4_4 : List Link := []
theorem coverss6_4_4 : Step s6_4_4 layer6_5 := step_of_checked (links := linkss6_4_4) (by decide +kernel)
end EFL13M33Three.DoubleSix
