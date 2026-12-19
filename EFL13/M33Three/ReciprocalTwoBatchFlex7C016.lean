module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchBal016
public import EFL13.M33Three.ReciprocalTwoBatchBal017
public import EFL13.M33Three.ReciprocalTwoBatchBal018
public import EFL13.M33Three.ReciprocalTwoBatchBal019
public import EFL13.M33Three.ReciprocalTwoBatchBal020
public import EFL13.M33Three.ReciprocalTwoBatchBal021
public import EFL13.M33Three.ReciprocalTwoBatchBal022
public import EFL13.M33Three.ReciprocalTwoBatchBal023
public import EFL13.M33Three.ReciprocalTwoBatchBal024
public import EFL13.M33Three.ReciprocalPoolDoneX7433025
public import EFL13.M33Three.ReciprocalTwoBatchBal026
public import EFL13.M33Three.ReciprocalTwoBatchBal027
public import EFL13.M33Three.ReciprocalTwoBatchBal028
public import EFL13.M33Three.ReciprocalTwoBatchBal029
public import EFL13.M33Three.ReciprocalTwoBatchBal030
public import EFL13.M33Three.ReciprocalTwoBatchBal031
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion7C016 : Layer := [[7, 25, 42, 52, 97, 194, 388], [7, 25, 42, 52, 97, 194, 400], [7, 25, 42, 52, 97, 194, 769], [7, 25, 42, 52, 97, 194, 770], [7, 25, 42, 52, 97, 194, 772], [7, 25, 42, 52, 97, 194, 784], [7, 25, 42, 52, 97, 194, 832], [7, 25, 42, 52, 97, 194, 896], [7, 25, 42, 52, 97, 385, 642], [7, 25, 42, 52, 97, 385, 672], [7, 25, 42, 52, 97, 385, 704], [7, 25, 42, 52, 97, 386, 644], [7, 25, 42, 52, 97, 386, 656], [7, 25, 42, 52, 97, 386, 704], [7, 25, 42, 52, 193, 322, 388], [7, 25, 42, 52, 193, 322, 392]]
theorem portion7C016v433 : SepPanel portion7C016 4 3 3 := by
  intro r h
  simp only [portion7C016,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX016.sep3
  · exact BalX017.sep3
  · exact BalX018.sep3
  · exact BalX019.sep3
  · exact BalX020.sep3
  · exact BalX021.sep3
  · exact BalX022.sep3
  · exact BalX023.sep3
  · exact BalX024.sep3
  · exact SepEntry.ofEntryAtLeastThree X7433025.verified (by decide) (by decide)
  · exact BalX026.sep3
  · exact BalX027.sep3
  · exact BalX028.sep3
  · exact BalX029.sep3
  · exact BalX030.sep3
  · exact BalX031.sep3
theorem portion7C016v443 : SepPanel portion7C016 4 4 3 := by
  intro r h
  simp only [portion7C016,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BalX016.sep4
  · exact BalX017.sep4
  · exact BalX018.sep4
  · exact BalX019.sep4
  · exact BalX020.sep4
  · exact BalX021.sep4
  · exact BalX022.sep4
  · exact BalX023.sep4
  · exact BalX024.sep4
  · exact reuseLast X7433025.verified (by decide)
  · exact BalX026.sep4
  · exact BalX027.sep4
  · exact BalX028.sep4
  · exact BalX029.sep4
  · exact BalX030.sep4
  · exact BalX031.sep4
end EFL13M33Three.QuadNine.Walk10
