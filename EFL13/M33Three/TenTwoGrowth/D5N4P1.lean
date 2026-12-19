module
public import EFL13.M33Three.TenTwoGrowth.Data

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def linkss5_4_4 : List Link := [⟨2,8,0,3582863130912528,3582862313280528⟩,⟨3,8,0,3582863130916368,3582862564938768⟩]
theorem coverss5_4_4 : Step s5_4_4 layer5_5 := step_of_checked (links := linkss5_4_4) (by decide +kernel)
def linkss5_4_5 : List Link := [⟨2,4,1,3582863703548688,3582863703548688⟩,⟨3,4,1,3582863703552528,3582863703552528⟩]
theorem coverss5_4_5 : Step s5_4_5 layer5_5 := step_of_checked (links := linkss5_4_5) (by decide +kernel)
def linkss5_4_6 : List Link := [⟨2,4,4,3582863703548688,3582863703548688⟩,⟨3,4,4,3582863703552528,3582863703552528⟩]
theorem coverss5_4_6 : Step s5_4_6 layer5_5 := step_of_checked (links := linkss5_4_6) (by decide +kernel)
def linkss5_4_7 : List Link := [⟨2,7,0,1821455721638928,695555934470928⟩,⟨2,12,0,3282623728397328,786878934893328⟩,⟨7,12,5,3582863703552528,3582863703552528⟩]
theorem coverss5_4_7 : Step s5_4_7 layer5_5 := step_of_checked (links := linkss5_4_7) (by decide +kernel)
end EFL13M33Three.TenTwoGrowth
