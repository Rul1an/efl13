module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal176
public import EFL13.M33Three.ReciprocalTwoBatchBal177
public import EFL13.M33Three.ReciprocalTwoBatchBal178
public import EFL13.M33Three.ReciprocalTwoBatchBal179
public import EFL13.M33Three.ReciprocalTwoBatchBal180
public import EFL13.M33Three.ReciprocalTwoBatchBal181
public import EFL13.M33Three.ReciprocalTwoBatchBal182
public import EFL13.M33Three.ReciprocalTwoBatchBal183
public import EFL13.M33Three.ReciprocalTwoBatchBal184
public import EFL13.M33Three.ReciprocalTwoBatchBal185
public import EFL13.M33Three.ReciprocalTwoBatchBal186
public import EFL13.M33Three.ReciprocalTwoBatchBal187
public import EFL13.M33Three.ReciprocalTwoBatchBal188
public import EFL13.M33Three.ReciprocalTwoBatchBal189
public import EFL13.M33Three.ReciprocalTwoBatchBal190
public import EFL13.M33Three.ReciprocalTwoBatchBal191
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C176 : Layer := [[7, 25, 42, 84, 194, 392, 672], [7, 25, 42, 84, 194, 392, 769], [7, 25, 42, 84, 194, 392, 770], [7, 25, 42, 84, 194, 392, 772], [7, 25, 42, 84, 194, 392, 784], [7, 25, 42, 84, 194, 392, 800], [7, 25, 42, 84, 194, 392, 832], [7, 25, 42, 84, 194, 416, 769], [7, 25, 42, 84, 194, 416, 770], [7, 25, 42, 84, 194, 416, 776], [7, 25, 42, 84, 194, 416, 784], [7, 25, 42, 84, 224, 385, 642], [7, 25, 42, 84, 224, 385, 770], [7, 25, 42, 84, 224, 385, 800], [7, 25, 42, 84, 224, 386, 644], [7, 25, 42, 84, 224, 386, 648]]
theorem portion7C176v433 : SepPanel portion7C176 4 3 3 := by
  intro r h
  simp only [portion7C176,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX176.sep3
  · exact BalX177.sep3
  · exact BalX178.sep3
  · exact BalX179.sep3
  · exact BalX180.sep3
  · exact BalX181.sep3
  · exact BalX182.sep3
  · exact BalX183.sep3
  · exact BalX184.sep3
  · exact BalX185.sep3
  · exact BalX186.sep3
  · exact BalX187.sep3
  · exact BalX188.sep3
  · exact BalX189.sep3
  · exact BalX190.sep3
  · exact BalX191.sep3
theorem portion7C176v443 : SepPanel portion7C176 4 4 3 := by
  intro r h
  simp only [portion7C176,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX176.sep4
  · exact BalX177.sep4
  · exact BalX178.sep4
  · exact BalX179.sep4
  · exact BalX180.sep4
  · exact BalX181.sep4
  · exact BalX182.sep4
  · exact BalX183.sep4
  · exact BalX184.sep4
  · exact BalX185.sep4
  · exact BalX186.sep4
  · exact BalX187.sep4
  · exact BalX188.sep4
  · exact BalX189.sep4
  · exact BalX190.sep4
  · exact BalX191.sep4
end EFL13M33Three.QuadNine.Walk10
