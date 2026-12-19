module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal144
public import EFL13.M33Three.ReciprocalTwoBatchBal145
public import EFL13.M33Three.ReciprocalTwoBatchBal146
public import EFL13.M33Three.ReciprocalTwoBatchBal147
public import EFL13.M33Three.ReciprocalTwoBatchBal148
public import EFL13.M33Three.ReciprocalTwoBatchBal149
public import EFL13.M33Three.ReciprocalTwoBatchBal150
public import EFL13.M33Three.ReciprocalTwoBatchBal151
public import EFL13.M33Three.ReciprocalTwoBatchBal152
public import EFL13.M33Three.ReciprocalTwoBatchBal153
public import EFL13.M33Three.ReciprocalTwoBatchBal154
public import EFL13.M33Three.ReciprocalTwoBatchBal155
public import EFL13.M33Three.ReciprocalTwoBatchBal156
public import EFL13.M33Three.ReciprocalTwoBatchBal157
public import EFL13.M33Three.ReciprocalTwoBatchBal158
public import EFL13.M33Three.ReciprocalTwoBatchBal159
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C144 : Layer := [[7, 25, 42, 84, 161, 352, 704], [7, 25, 42, 84, 161, 352, 769], [7, 25, 42, 84, 161, 352, 770], [7, 25, 42, 84, 161, 352, 772], [7, 25, 42, 84, 161, 352, 896], [7, 25, 42, 84, 161, 388, 656], [7, 25, 42, 84, 161, 388, 784], [7, 25, 42, 84, 161, 388, 832], [7, 25, 42, 84, 161, 448, 769], [7, 25, 42, 84, 161, 448, 770], [7, 25, 42, 84, 161, 448, 772], [7, 25, 42, 84, 161, 448, 800], [7, 25, 42, 84, 176, 194, 385], [7, 25, 42, 84, 176, 194, 769], [7, 25, 42, 84, 176, 194, 770], [7, 25, 42, 84, 194, 292, 385]]
theorem portion7C144v433 : SepPanel portion7C144 4 3 3 := by
  intro r h
  simp only [portion7C144,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX144.sep3
  · exact BalX145.sep3
  · exact BalX146.sep3
  · exact BalX147.sep3
  · exact BalX148.sep3
  · exact BalX149.sep3
  · exact BalX150.sep3
  · exact BalX151.sep3
  · exact BalX152.sep3
  · exact BalX153.sep3
  · exact BalX154.sep3
  · exact BalX155.sep3
  · exact BalX156.sep3
  · exact BalX157.sep3
  · exact BalX158.sep3
  · exact BalX159.sep3
theorem portion7C144v443 : SepPanel portion7C144 4 4 3 := by
  intro r h
  simp only [portion7C144,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX144.sep4
  · exact BalX145.sep4
  · exact BalX146.sep4
  · exact BalX147.sep4
  · exact BalX148.sep4
  · exact BalX149.sep4
  · exact BalX150.sep4
  · exact BalX151.sep4
  · exact BalX152.sep4
  · exact BalX153.sep4
  · exact BalX154.sep4
  · exact BalX155.sep4
  · exact BalX156.sep4
  · exact BalX157.sep4
  · exact BalX158.sep4
  · exact BalX159.sep4
end EFL13M33Three.QuadNine.Walk10
