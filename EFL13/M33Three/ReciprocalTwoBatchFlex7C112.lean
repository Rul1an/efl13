module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal112
public import EFL13.M33Three.ReciprocalTwoBatchBal113
public import EFL13.M33Three.ReciprocalTwoBatchBal114
public import EFL13.M33Three.ReciprocalTwoBatchBal115
public import EFL13.M33Three.ReciprocalTwoBatchBal116
public import EFL13.M33Three.ReciprocalTwoBatchBal117
public import EFL13.M33Three.ReciprocalTwoBatchBal118
public import EFL13.M33Three.ReciprocalTwoBatchBal119
public import EFL13.M33Three.ReciprocalTwoBatchBal120
public import EFL13.M33Three.ReciprocalTwoBatchBal121
public import EFL13.M33Three.ReciprocalTwoBatchBal122
public import EFL13.M33Three.ReciprocalTwoBatchBal123
public import EFL13.M33Three.ReciprocalTwoBatchBal124
public import EFL13.M33Three.ReciprocalTwoBatchBal125
public import EFL13.M33Three.ReciprocalTwoBatchBal126
public import EFL13.M33Three.ReciprocalTwoBatchBal127
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C112 : Layer := [[7, 25, 42, 84, 146, 352, 385], [7, 25, 42, 84, 146, 352, 641], [7, 25, 42, 84, 146, 352, 672], [7, 25, 42, 84, 146, 352, 769], [7, 25, 42, 84, 146, 352, 770], [7, 25, 42, 84, 146, 352, 772], [7, 25, 42, 84, 146, 352, 896], [7, 25, 42, 84, 146, 416, 704], [7, 25, 42, 84, 146, 416, 769], [7, 25, 42, 84, 146, 416, 770], [7, 25, 42, 84, 146, 416, 772], [7, 25, 42, 84, 146, 416, 776], [7, 25, 42, 84, 146, 416, 784], [7, 25, 42, 84, 146, 416, 832], [7, 25, 42, 84, 161, 321, 608], [7, 25, 42, 84, 161, 321, 770]]
theorem portion7C112v433 : SepPanel portion7C112 4 3 3 := by
  intro r h
  simp only [portion7C112,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX112.sep3
  · exact BalX113.sep3
  · exact BalX114.sep3
  · exact BalX115.sep3
  · exact BalX116.sep3
  · exact BalX117.sep3
  · exact BalX118.sep3
  · exact BalX119.sep3
  · exact BalX120.sep3
  · exact BalX121.sep3
  · exact BalX122.sep3
  · exact BalX123.sep3
  · exact BalX124.sep3
  · exact BalX125.sep3
  · exact BalX126.sep3
  · exact BalX127.sep3
theorem portion7C112v443 : SepPanel portion7C112 4 4 3 := by
  intro r h
  simp only [portion7C112,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX112.sep4
  · exact BalX113.sep4
  · exact BalX114.sep4
  · exact BalX115.sep4
  · exact BalX116.sep4
  · exact BalX117.sep4
  · exact BalX118.sep4
  · exact BalX119.sep4
  · exact BalX120.sep4
  · exact BalX121.sep4
  · exact BalX122.sep4
  · exact BalX123.sep4
  · exact BalX124.sep4
  · exact BalX125.sep4
  · exact BalX126.sep4
  · exact BalX127.sep4
end EFL13M33Three.QuadNine.Walk10
