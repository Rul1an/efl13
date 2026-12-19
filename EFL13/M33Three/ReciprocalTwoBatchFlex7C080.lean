module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal080
public import EFL13.M33Three.ReciprocalTwoBatchBal081
public import EFL13.M33Three.ReciprocalTwoBatchBal082
public import EFL13.M33Three.ReciprocalTwoBatchBal083
public import EFL13.M33Three.ReciprocalTwoBatchBal084
public import EFL13.M33Three.ReciprocalTwoBatchBal085
public import EFL13.M33Three.ReciprocalTwoBatchBal086
public import EFL13.M33Three.ReciprocalTwoBatchBal087
public import EFL13.M33Three.ReciprocalTwoBatchBal088
public import EFL13.M33Three.ReciprocalTwoBatchBal089
public import EFL13.M33Three.ReciprocalTwoBatchBal090
public import EFL13.M33Three.ReciprocalTwoBatchBal091
public import EFL13.M33Three.ReciprocalTwoBatchBal092
public import EFL13.M33Three.ReciprocalTwoBatchBal093
public import EFL13.M33Three.ReciprocalTwoBatchBal094
public import EFL13.M33Three.ReciprocalTwoBatchBal095
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C080 : Layer := [[7, 25, 42, 84, 146, 289, 608], [7, 25, 42, 84, 146, 289, 641], [7, 25, 42, 84, 146, 289, 644], [7, 25, 42, 84, 146, 289, 648], [7, 25, 42, 84, 146, 289, 672], [7, 25, 42, 84, 146, 289, 704], [7, 25, 42, 84, 146, 289, 770], [7, 25, 42, 84, 146, 289, 772], [7, 25, 42, 84, 146, 289, 784], [7, 25, 42, 84, 146, 289, 832], [7, 25, 42, 84, 146, 289, 896], [7, 25, 42, 84, 146, 292, 328], [7, 25, 42, 84, 146, 292, 448], [7, 25, 42, 84, 146, 292, 560], [7, 25, 42, 84, 146, 292, 578], [7, 25, 42, 84, 146, 292, 584]]
theorem portion7C080v433 : SepPanel portion7C080 4 3 3 := by
  intro r h
  simp only [portion7C080,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX080.sep3
  · exact BalX081.sep3
  · exact BalX082.sep3
  · exact BalX083.sep3
  · exact BalX084.sep3
  · exact BalX085.sep3
  · exact BalX086.sep3
  · exact BalX087.sep3
  · exact BalX088.sep3
  · exact BalX089.sep3
  · exact BalX090.sep3
  · exact BalX091.sep3
  · exact BalX092.sep3
  · exact BalX093.sep3
  · exact BalX094.sep3
  · exact BalX095.sep3
theorem portion7C080v443 : SepPanel portion7C080 4 4 3 := by
  intro r h
  simp only [portion7C080,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX080.sep4
  · exact BalX081.sep4
  · exact BalX082.sep4
  · exact BalX083.sep4
  · exact BalX084.sep4
  · exact BalX085.sep4
  · exact BalX086.sep4
  · exact BalX087.sep4
  · exact BalX088.sep4
  · exact BalX089.sep4
  · exact BalX090.sep4
  · exact BalX091.sep4
  · exact BalX092.sep4
  · exact BalX093.sep4
  · exact BalX094.sep4
  · exact BalX095.sep4
end EFL13M33Three.QuadNine.Walk10
