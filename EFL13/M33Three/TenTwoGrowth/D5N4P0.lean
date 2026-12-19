module
public import EFL13.M33Three.TenTwoGrowth.Data

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def linkss5_4_0 : List Link := [⟨2,5,0,3582863703552528,3582863703552528⟩,⟨2,6,1,3582863700346128,3582863700346128⟩,⟨5,6,1,3582863703552528,3582863703552528⟩]
theorem coverss5_4_0 : Step s5_4_0 layer5_5 := step_of_checked (links := linkss5_4_0) (by decide +kernel)
def linkss5_4_1 : List Link := [⟨2,5,0,1481207394908688,1181246882031888⟩,⟨2,8,0,1481220528323088,1181457016662288⟩,⟨5,8,2,3582863703552528,3582863703552528⟩]
theorem coverss5_4_1 : Step s5_4_1 layer5_5 := step_of_checked (links := linkss5_4_1) (by decide +kernel)
def linkss5_4_2 : List Link := [⟨2,5,1,620495948790288,1181246878825488⟩,⟨2,12,1,2682143778847248,1181750210815248⟩,⟨5,12,3,3582863703552528,3582863703552528⟩]
theorem coverss5_4_2 : Step s5_4_2 layer5_5 := step_of_checked (links := linkss5_4_2) (by decide +kernel)
def linkss5_4_3 : List Link := [⟨2,7,1,620496017856528,1781425608768528⟩,⟨2,12,1,2081664024614928,1781427002246928⟩,⟨7,12,4,3582863703552528,3582863703552528⟩]
theorem coverss5_4_3 : Step s5_4_3 layer5_5 := step_of_checked (links := linkss5_4_3) (by decide +kernel)
end EFL13M33Three.TenTwoGrowth
