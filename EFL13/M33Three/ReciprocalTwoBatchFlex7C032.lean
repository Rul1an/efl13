module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal032
public import EFL13.M33Three.ReciprocalTwoBatchBal033
public import EFL13.M33Three.ReciprocalTwoBatchBal034
public import EFL13.M33Three.ReciprocalTwoBatchBal035
public import EFL13.M33Three.ReciprocalTwoBatchBal036
public import EFL13.M33Three.ReciprocalTwoBatchBal037
public import EFL13.M33Three.ReciprocalTwoBatchBal038
public import EFL13.M33Three.ReciprocalTwoBatchBal039
public import EFL13.M33Three.ReciprocalTwoBatchBal040
public import EFL13.M33Three.ReciprocalTwoBatchBal041
public import EFL13.M33Three.ReciprocalTwoBatchBal042
public import EFL13.M33Three.ReciprocalTwoBatchBal043
public import EFL13.M33Three.ReciprocalPoolDoneX7433044
public import EFL13.M33Three.ReciprocalTwoBatchBal045
public import EFL13.M33Three.ReciprocalTwoBatchBal046
public import EFL13.M33Three.ReciprocalTwoBatchBal047
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C032 : Layer := [[7, 25, 42, 52, 193, 322, 400], [7, 25, 42, 52, 193, 322, 580], [7, 25, 42, 52, 193, 322, 584], [7, 25, 42, 52, 193, 322, 592], [7, 25, 42, 52, 193, 322, 644], [7, 25, 42, 52, 193, 322, 648], [7, 25, 42, 52, 193, 322, 656], [7, 25, 42, 52, 193, 322, 769], [7, 25, 42, 52, 193, 322, 784], [7, 25, 42, 52, 193, 322, 896], [7, 25, 42, 52, 193, 352, 769], [7, 25, 42, 52, 193, 352, 896], [7, 25, 42, 84, 97, 146, 164], [7, 25, 42, 84, 97, 146, 268], [7, 25, 42, 84, 97, 146, 292], [7, 25, 42, 84, 97, 146, 322]]
theorem portion7C032v433 : SepPanel portion7C032 4 3 3 := by
  intro r h
  simp only [portion7C032,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX032.sep3
  · exact BalX033.sep3
  · exact BalX034.sep3
  · exact BalX035.sep3
  · exact BalX036.sep3
  · exact BalX037.sep3
  · exact BalX038.sep3
  · exact BalX039.sep3
  · exact BalX040.sep3
  · exact BalX041.sep3
  · exact BalX042.sep3
  · exact BalX043.sep3
  · exact SepEntry.ofEntryAtLeastThree X7433044.verified (by decide) (by decide)
  · exact BalX045.sep3
  · exact BalX046.sep3
  · exact BalX047.sep3
theorem portion7C032v443 : SepPanel portion7C032 4 4 3 := by
  intro r h
  simp only [portion7C032,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX032.sep4
  · exact BalX033.sep4
  · exact BalX034.sep4
  · exact BalX035.sep4
  · exact BalX036.sep4
  · exact BalX037.sep4
  · exact BalX038.sep4
  · exact BalX039.sep4
  · exact BalX040.sep4
  · exact BalX041.sep4
  · exact BalX042.sep4
  · exact BalX043.sep4
  · exact reuseLast X7433044.verified (by decide)
  · exact BalX045.sep4
  · exact BalX046.sep4
  · exact BalX047.sep4
end EFL13M33Three.QuadNine.Walk10
