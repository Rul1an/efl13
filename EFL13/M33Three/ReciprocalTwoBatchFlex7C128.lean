module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal128
public import EFL13.M33Three.ReciprocalTwoBatchBal129
public import EFL13.M33Three.ReciprocalTwoBatchBal130
public import EFL13.M33Three.ReciprocalTwoBatchBal131
public import EFL13.M33Three.ReciprocalTwoBatchBal132
public import EFL13.M33Three.ReciprocalTwoBatchBal133
public import EFL13.M33Three.ReciprocalTwoBatchBal134
public import EFL13.M33Three.ReciprocalTwoBatchBal135
public import EFL13.M33Three.ReciprocalTwoBatchBal136
public import EFL13.M33Three.ReciprocalTwoBatchBal137
public import EFL13.M33Three.ReciprocalTwoBatchBal138
public import EFL13.M33Three.ReciprocalTwoBatchBal139
public import EFL13.M33Three.ReciprocalTwoBatchBal140
public import EFL13.M33Three.ReciprocalTwoBatchBal141
public import EFL13.M33Three.ReciprocalTwoBatchBal142
public import EFL13.M33Three.ReciprocalTwoBatchBal143
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C128 : Layer := [[7, 25, 42, 84, 161, 321, 800], [7, 25, 42, 84, 161, 321, 896], [7, 25, 42, 84, 161, 322, 388], [7, 25, 42, 84, 161, 322, 400], [7, 25, 42, 84, 161, 322, 584], [7, 25, 42, 84, 161, 322, 608], [7, 25, 42, 84, 161, 322, 644], [7, 25, 42, 84, 161, 322, 656], [7, 25, 42, 84, 161, 322, 704], [7, 25, 42, 84, 161, 322, 769], [7, 25, 42, 84, 161, 322, 772], [7, 25, 42, 84, 161, 322, 776], [7, 25, 42, 84, 161, 322, 784], [7, 25, 42, 84, 161, 322, 800], [7, 25, 42, 84, 161, 322, 896], [7, 25, 42, 84, 161, 352, 644]]
theorem portion7C128v433 : SepPanel portion7C128 4 3 3 := by
  intro r h
  simp only [portion7C128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX128.sep3
  · exact BalX129.sep3
  · exact BalX130.sep3
  · exact BalX131.sep3
  · exact BalX132.sep3
  · exact BalX133.sep3
  · exact BalX134.sep3
  · exact BalX135.sep3
  · exact BalX136.sep3
  · exact BalX137.sep3
  · exact BalX138.sep3
  · exact BalX139.sep3
  · exact BalX140.sep3
  · exact BalX141.sep3
  · exact BalX142.sep3
  · exact BalX143.sep3
theorem portion7C128v443 : SepPanel portion7C128 4 4 3 := by
  intro r h
  simp only [portion7C128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX128.sep4
  · exact BalX129.sep4
  · exact BalX130.sep4
  · exact BalX131.sep4
  · exact BalX132.sep4
  · exact BalX133.sep4
  · exact BalX134.sep4
  · exact BalX135.sep4
  · exact BalX136.sep4
  · exact BalX137.sep4
  · exact BalX138.sep4
  · exact BalX139.sep4
  · exact BalX140.sep4
  · exact BalX141.sep4
  · exact BalX142.sep4
  · exact BalX143.sep4
end EFL13M33Three.QuadNine.Walk10
