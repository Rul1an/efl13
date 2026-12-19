module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal048
public import EFL13.M33Three.ReciprocalTwoBatchBal049
public import EFL13.M33Three.ReciprocalTwoBatchBal050
public import EFL13.M33Three.ReciprocalTwoBatchBal051
public import EFL13.M33Three.ReciprocalTwoBatchBal052
public import EFL13.M33Three.ReciprocalTwoBatchBal053
public import EFL13.M33Three.ReciprocalTwoBatchBal054
public import EFL13.M33Three.ReciprocalTwoBatchBal055
public import EFL13.M33Three.ReciprocalTwoBatchBal056
public import EFL13.M33Three.ReciprocalTwoBatchBal057
public import EFL13.M33Three.ReciprocalTwoBatchBal058
public import EFL13.M33Three.ReciprocalTwoBatchBal059
public import EFL13.M33Three.ReciprocalTwoBatchBal060
public import EFL13.M33Three.ReciprocalTwoBatchBal061
public import EFL13.M33Three.ReciprocalTwoBatchBal062
public import EFL13.M33Three.ReciprocalTwoBatchBal063
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C048 : Layer := [[7, 25, 42, 84, 97, 146, 385], [7, 25, 42, 84, 97, 146, 388], [7, 25, 42, 84, 97, 146, 416], [7, 25, 42, 84, 97, 146, 769], [7, 25, 42, 84, 97, 146, 770], [7, 25, 42, 84, 97, 146, 772], [7, 25, 42, 84, 97, 146, 800], [7, 25, 42, 84, 97, 146, 896], [7, 25, 42, 84, 97, 385, 642], [7, 25, 42, 84, 97, 386, 644], [7, 25, 42, 84, 97, 386, 648], [7, 25, 42, 84, 97, 386, 656], [7, 25, 42, 84, 146, 224, 268], [7, 25, 42, 84, 146, 224, 289], [7, 25, 42, 84, 146, 224, 292], [7, 25, 42, 84, 146, 224, 322]]
theorem portion7C048v433 : SepPanel portion7C048 4 3 3 := by
  intro r h
  simp only [portion7C048,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX048.sep3
  · exact BalX049.sep3
  · exact BalX050.sep3
  · exact BalX051.sep3
  · exact BalX052.sep3
  · exact BalX053.sep3
  · exact BalX054.sep3
  · exact BalX055.sep3
  · exact BalX056.sep3
  · exact BalX057.sep3
  · exact BalX058.sep3
  · exact BalX059.sep3
  · exact BalX060.sep3
  · exact BalX061.sep3
  · exact BalX062.sep3
  · exact BalX063.sep3
theorem portion7C048v443 : SepPanel portion7C048 4 4 3 := by
  intro r h
  simp only [portion7C048,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX048.sep4
  · exact BalX049.sep4
  · exact BalX050.sep4
  · exact BalX051.sep4
  · exact BalX052.sep4
  · exact BalX053.sep4
  · exact BalX054.sep4
  · exact BalX055.sep4
  · exact BalX056.sep4
  · exact BalX057.sep4
  · exact BalX058.sep4
  · exact BalX059.sep4
  · exact BalX060.sep4
  · exact BalX061.sep4
  · exact BalX062.sep4
  · exact BalX063.sep4
end EFL13M33Three.QuadNine.Walk10
