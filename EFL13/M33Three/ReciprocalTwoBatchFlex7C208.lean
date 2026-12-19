module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal208
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C208 : Layer := [[7, 25, 42, 193, 324, 672, 784]]
theorem portion7C208v433 : SepPanel portion7C208 4 3 3 := by
  intro r h
  simp only [portion7C208,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact BalX208.sep3
theorem portion7C208v443 : SepPanel portion7C208 4 4 3 := by
  intro r h
  simp only [portion7C208,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact BalX208.sep4
end EFL13M33Three.QuadNine.Walk10
