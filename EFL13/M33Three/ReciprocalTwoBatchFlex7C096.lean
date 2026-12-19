module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal096
public import EFL13.M33Three.ReciprocalTwoBatchBal097
public import EFL13.M33Three.ReciprocalTwoBatchBal098
public import EFL13.M33Three.ReciprocalTwoBatchBal099
public import EFL13.M33Three.ReciprocalTwoBatchBal100
public import EFL13.M33Three.ReciprocalTwoBatchBal101
public import EFL13.M33Three.ReciprocalTwoBatchBal102
public import EFL13.M33Three.ReciprocalTwoBatchBal103
public import EFL13.M33Three.ReciprocalTwoBatchBal104
public import EFL13.M33Three.ReciprocalTwoBatchBal105
public import EFL13.M33Three.ReciprocalPoolDoneX7433106
public import EFL13.M33Three.ReciprocalTwoBatchBal107
public import EFL13.M33Three.ReciprocalTwoBatchBal108
public import EFL13.M33Three.ReciprocalTwoBatchBal109
public import EFL13.M33Three.ReciprocalTwoBatchBal110
public import EFL13.M33Three.ReciprocalTwoBatchBal111
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C096 : Layer := [[7, 25, 42, 84, 146, 292, 608], [7, 25, 42, 84, 146, 292, 641], [7, 25, 42, 84, 146, 292, 672], [7, 25, 42, 84, 146, 292, 704], [7, 25, 42, 84, 146, 292, 769], [7, 25, 42, 84, 146, 292, 770], [7, 25, 42, 84, 146, 292, 776], [7, 25, 42, 84, 146, 292, 784], [7, 25, 42, 84, 146, 292, 832], [7, 25, 42, 84, 146, 292, 896], [7, 25, 42, 84, 146, 304, 322], [7, 25, 42, 84, 146, 322, 416], [7, 25, 42, 84, 146, 322, 560], [7, 25, 42, 84, 146, 322, 672], [7, 25, 42, 84, 146, 322, 776], [7, 25, 42, 84, 146, 322, 800]]
theorem portion7C096v433 : SepPanel portion7C096 4 3 3 := by
  intro r h
  simp only [portion7C096,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX096.sep3
  · exact BalX097.sep3
  · exact BalX098.sep3
  · exact BalX099.sep3
  · exact BalX100.sep3
  · exact BalX101.sep3
  · exact BalX102.sep3
  · exact BalX103.sep3
  · exact BalX104.sep3
  · exact BalX105.sep3
  · exact SepEntry.ofEntryAtLeastThree X7433106.verified (by decide) (by decide)
  · exact BalX107.sep3
  · exact BalX108.sep3
  · exact BalX109.sep3
  · exact BalX110.sep3
  · exact BalX111.sep3
theorem portion7C096v443 : SepPanel portion7C096 4 4 3 := by
  intro r h
  simp only [portion7C096,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX096.sep4
  · exact BalX097.sep4
  · exact BalX098.sep4
  · exact BalX099.sep4
  · exact BalX100.sep4
  · exact BalX101.sep4
  · exact BalX102.sep4
  · exact BalX103.sep4
  · exact BalX104.sep4
  · exact BalX105.sep4
  · exact reuseLast X7433106.verified (by decide)
  · exact BalX107.sep4
  · exact BalX108.sep4
  · exact BalX109.sep4
  · exact BalX110.sep4
  · exact BalX111.sep4
end EFL13M33Three.QuadNine.Walk10
