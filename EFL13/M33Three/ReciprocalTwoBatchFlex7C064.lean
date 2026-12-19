module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal064
public import EFL13.M33Three.ReciprocalTwoBatchBal065
public import EFL13.M33Three.ReciprocalTwoBatchBal066
public import EFL13.M33Three.ReciprocalTwoBatchBal067
public import EFL13.M33Three.ReciprocalTwoBatchBal068
public import EFL13.M33Three.ReciprocalTwoBatchBal069
public import EFL13.M33Three.ReciprocalTwoBatchBal070
public import EFL13.M33Three.ReciprocalTwoBatchBal071
public import EFL13.M33Three.ReciprocalTwoBatchBal072
public import EFL13.M33Three.ReciprocalTwoBatchBal073
public import EFL13.M33Three.ReciprocalTwoBatchBal074
public import EFL13.M33Three.ReciprocalTwoBatchBal075
public import EFL13.M33Three.ReciprocalTwoBatchBal076
public import EFL13.M33Three.ReciprocalTwoBatchBal077
public import EFL13.M33Three.ReciprocalTwoBatchBal078
public import EFL13.M33Three.ReciprocalTwoBatchBal079
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C064 : Layer := [[7, 25, 42, 84, 146, 224, 385], [7, 25, 42, 84, 146, 224, 388], [7, 25, 42, 84, 146, 224, 769], [7, 25, 42, 84, 146, 224, 770], [7, 25, 42, 84, 146, 224, 772], [7, 25, 42, 84, 146, 224, 800], [7, 25, 42, 84, 146, 224, 896], [7, 25, 42, 84, 146, 268, 545], [7, 25, 42, 84, 146, 268, 578], [7, 25, 42, 84, 146, 268, 608], [7, 25, 42, 84, 146, 268, 672], [7, 25, 42, 84, 146, 289, 448], [7, 25, 42, 84, 146, 289, 548], [7, 25, 42, 84, 146, 289, 577], [7, 25, 42, 84, 146, 289, 578], [7, 25, 42, 84, 146, 289, 584]]
theorem portion7C064v433 : SepPanel portion7C064 4 3 3 := by
  intro r h
  simp only [portion7C064,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX064.sep3
  · exact BalX065.sep3
  · exact BalX066.sep3
  · exact BalX067.sep3
  · exact BalX068.sep3
  · exact BalX069.sep3
  · exact BalX070.sep3
  · exact BalX071.sep3
  · exact BalX072.sep3
  · exact BalX073.sep3
  · exact BalX074.sep3
  · exact BalX075.sep3
  · exact BalX076.sep3
  · exact BalX077.sep3
  · exact BalX078.sep3
  · exact BalX079.sep3
theorem portion7C064v443 : SepPanel portion7C064 4 4 3 := by
  intro r h
  simp only [portion7C064,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX064.sep4
  · exact BalX065.sep4
  · exact BalX066.sep4
  · exact BalX067.sep4
  · exact BalX068.sep4
  · exact BalX069.sep4
  · exact BalX070.sep4
  · exact BalX071.sep4
  · exact BalX072.sep4
  · exact BalX073.sep4
  · exact BalX074.sep4
  · exact BalX075.sep4
  · exact BalX076.sep4
  · exact BalX077.sep4
  · exact BalX078.sep4
  · exact BalX079.sep4
end EFL13M33Three.QuadNine.Walk10
