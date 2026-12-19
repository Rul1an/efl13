module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal160
public import EFL13.M33Three.ReciprocalTwoBatchBal161
public import EFL13.M33Three.ReciprocalTwoBatchBal162
public import EFL13.M33Three.ReciprocalTwoBatchBal163
public import EFL13.M33Three.ReciprocalTwoBatchBal164
public import EFL13.M33Three.ReciprocalTwoBatchBal165
public import EFL13.M33Three.ReciprocalTwoBatchBal166
public import EFL13.M33Three.ReciprocalTwoBatchBal167
public import EFL13.M33Three.ReciprocalTwoBatchBal168
public import EFL13.M33Three.ReciprocalTwoBatchBal169
public import EFL13.M33Three.ReciprocalTwoBatchBal170
public import EFL13.M33Three.ReciprocalTwoBatchBal171
public import EFL13.M33Three.ReciprocalTwoBatchBal172
public import EFL13.M33Three.ReciprocalTwoBatchBal173
public import EFL13.M33Three.ReciprocalTwoBatchBal174
public import EFL13.M33Three.ReciprocalTwoBatchBal175
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C160 : Layer := [[7, 25, 42, 84, 194, 304, 385], [7, 25, 42, 84, 194, 304, 548], [7, 25, 42, 84, 194, 304, 608], [7, 25, 42, 84, 194, 304, 641], [7, 25, 42, 84, 194, 304, 672], [7, 25, 42, 84, 194, 304, 770], [7, 25, 42, 84, 194, 304, 772], [7, 25, 42, 84, 194, 304, 896], [7, 25, 42, 84, 194, 328, 672], [7, 25, 42, 84, 194, 328, 770], [7, 25, 42, 84, 194, 385, 548], [7, 25, 42, 84, 194, 385, 648], [7, 25, 42, 84, 194, 385, 776], [7, 25, 42, 84, 194, 385, 784], [7, 25, 42, 84, 194, 385, 800], [7, 25, 42, 84, 194, 392, 608]]
theorem portion7C160v433 : SepPanel portion7C160 4 3 3 := by
  intro r h
  simp only [portion7C160,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX160.sep3
  · exact BalX161.sep3
  · exact BalX162.sep3
  · exact BalX163.sep3
  · exact BalX164.sep3
  · exact BalX165.sep3
  · exact BalX166.sep3
  · exact BalX167.sep3
  · exact BalX168.sep3
  · exact BalX169.sep3
  · exact BalX170.sep3
  · exact BalX171.sep3
  · exact BalX172.sep3
  · exact BalX173.sep3
  · exact BalX174.sep3
  · exact BalX175.sep3
theorem portion7C160v443 : SepPanel portion7C160 4 4 3 := by
  intro r h
  simp only [portion7C160,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX160.sep4
  · exact BalX161.sep4
  · exact BalX162.sep4
  · exact BalX163.sep4
  · exact BalX164.sep4
  · exact BalX165.sep4
  · exact BalX166.sep4
  · exact BalX167.sep4
  · exact BalX168.sep4
  · exact BalX169.sep4
  · exact BalX170.sep4
  · exact BalX171.sep4
  · exact BalX172.sep4
  · exact BalX173.sep4
  · exact BalX174.sep4
  · exact BalX175.sep4
end EFL13M33Three.QuadNine.Walk10
