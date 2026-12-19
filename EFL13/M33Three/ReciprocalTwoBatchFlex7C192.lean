module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal192
public import EFL13.M33Three.ReciprocalTwoBatchBal193
public import EFL13.M33Three.ReciprocalTwoBatchBal194
public import EFL13.M33Three.ReciprocalTwoBatchBal195
public import EFL13.M33Three.ReciprocalTwoBatchBal196
public import EFL13.M33Three.ReciprocalTwoBatchBal197
public import EFL13.M33Three.ReciprocalTwoBatchBal198
public import EFL13.M33Three.ReciprocalTwoBatchBal199
public import EFL13.M33Three.ReciprocalTwoBatchBal200
public import EFL13.M33Three.ReciprocalTwoBatchBal201
public import EFL13.M33Three.ReciprocalTwoBatchBal202
public import EFL13.M33Three.ReciprocalTwoBatchBal203
public import EFL13.M33Three.ReciprocalTwoBatchBal204
public import EFL13.M33Three.ReciprocalTwoBatchBal205
public import EFL13.M33Three.ReciprocalTwoBatchBal206
public import EFL13.M33Three.ReciprocalTwoBatchBal207
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C192 : Layer := [[7, 25, 42, 84, 224, 386, 656], [7, 25, 42, 84, 224, 386, 769], [7, 25, 42, 84, 224, 386, 772], [7, 25, 42, 84, 224, 386, 776], [7, 25, 42, 84, 224, 386, 784], [7, 25, 42, 84, 224, 386, 800], [7, 25, 42, 84, 224, 386, 832], [7, 25, 42, 84, 385, 672, 832], [7, 25, 42, 84, 386, 648, 832], [7, 25, 42, 84, 386, 672, 832], [7, 25, 42, 97, 386, 656, 832], [7, 25, 42, 97, 388, 656, 832], [7, 25, 42, 193, 322, 656, 800], [7, 25, 42, 193, 322, 672, 784], [7, 25, 42, 193, 324, 656, 800], [7, 25, 42, 193, 324, 672, 776]]
theorem portion7C192v433 : SepPanel portion7C192 4 3 3 := by
  intro r h
  simp only [portion7C192,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX192.sep3
  · exact BalX193.sep3
  · exact BalX194.sep3
  · exact BalX195.sep3
  · exact BalX196.sep3
  · exact BalX197.sep3
  · exact BalX198.sep3
  · exact BalX199.sep3
  · exact BalX200.sep3
  · exact BalX201.sep3
  · exact BalX202.sep3
  · exact BalX203.sep3
  · exact BalX204.sep3
  · exact BalX205.sep3
  · exact BalX206.sep3
  · exact BalX207.sep3
theorem portion7C192v443 : SepPanel portion7C192 4 4 3 := by
  intro r h
  simp only [portion7C192,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX192.sep4
  · exact BalX193.sep4
  · exact BalX194.sep4
  · exact BalX195.sep4
  · exact BalX196.sep4
  · exact BalX197.sep4
  · exact BalX198.sep4
  · exact BalX199.sep4
  · exact BalX200.sep4
  · exact BalX201.sep4
  · exact BalX202.sep4
  · exact BalX203.sep4
  · exact BalX204.sep4
  · exact BalX205.sep4
  · exact BalX206.sep4
  · exact BalX207.sep4
end EFL13M33Three.QuadNine.Walk10
