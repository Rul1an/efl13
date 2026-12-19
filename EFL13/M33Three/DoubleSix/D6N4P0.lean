module
public import EFL13.M33Three.DoubleSix.Data
@[expose] public section
namespace EFL13M33Three.DoubleSix
open EFL13M33Three.TenTwo
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def linkss6_4_0 : List Link := [⟨7,12,0,3582863703552528,3582863703552528⟩]
theorem coverss6_4_0 : Step s6_4_0 layer6_5 := step_of_checked (links := linkss6_4_0) (by decide +kernel)
def linkss6_4_1 : List Link := [⟨3,12,1,3582863703552528,3582863703552528⟩]
theorem coverss6_4_1 : Step s6_4_1 layer6_5 := step_of_checked (links := linkss6_4_1) (by decide +kernel)
def linkss6_4_2 : List Link := [⟨3,6,0,3582863703552528,3582863703552528⟩]
theorem coverss6_4_2 : Step s6_4_2 layer6_5 := step_of_checked (links := linkss6_4_2) (by decide +kernel)
def linkss6_4_3 : List Link := []
theorem coverss6_4_3 : Step s6_4_3 layer6_5 := step_of_checked (links := linkss6_4_3) (by decide +kernel)
end EFL13M33Three.DoubleSix
