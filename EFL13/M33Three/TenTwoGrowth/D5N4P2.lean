module
public import EFL13.M33Three.TenTwoGrowth.Data

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def linkss5_4_8 : List Link := [⟨2,3,1,620495948659728,620495948659728⟩,⟨2,12,1,3282623728397328,786878934893328⟩,⟨3,12,6,3582863703552528,3582863703552528⟩]
theorem coverss5_4_8 : Step s5_4_8 layer5_5 := step_of_checked (links := linkss5_4_8) (by decide +kernel)
def linkss5_4_9 : List Link := [⟨2,3,4,3582863634355728,3582863634355728⟩,⟨2,6,4,3582863685658128,3582863637562128⟩,⟨3,6,5,3582863703552528,3582863703552528⟩]
theorem coverss5_4_9 : Step s5_4_9 layer5_5 := step_of_checked (links := linkss5_4_9) (by decide +kernel)
def linkss5_4_10 : List Link := [⟨2,3,2,3582863703421968,3582863703421968⟩,⟨2,4,2,3582863703483408,3582863703425808⟩]
theorem coverss5_4_10 : Step s5_4_10 layer5_5 := step_of_checked (links := linkss5_4_10) (by decide +kernel)
def linkss5_4_11 : List Link := [⟨2,3,3,3582863703421968,3582863703421968⟩,⟨2,4,3,3582863703483408,3582863703425808⟩]
theorem coverss5_4_11 : Step s5_4_11 layer5_5 := step_of_checked (links := linkss5_4_11) (by decide +kernel)
end EFL13M33Three.TenTwoGrowth
