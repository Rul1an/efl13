module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchPair6443016
public import EFL13.M33Three.ReciprocalTwoBatchPair6444016
public import EFL13.M33Three.ReciprocalTwoBatchPair6443017
public import EFL13.M33Three.ReciprocalTwoBatchPair6444017
public import EFL13.M33Three.ReciprocalTwoBatchPair6443018
public import EFL13.M33Three.ReciprocalTwoBatchPair6444018
public import EFL13.M33Three.ReciprocalTwoBatchPair6443019
public import EFL13.M33Three.ReciprocalTwoBatchPair6444019
public import EFL13.M33Three.ReciprocalTwoBatchPair6443020
public import EFL13.M33Three.ReciprocalTwoBatchPair6444020
public import EFL13.M33Three.ReciprocalTwoBatchPair6443021
public import EFL13.M33Three.ReciprocalTwoBatchPair6444021
public import EFL13.M33Three.ReciprocalTwoBatchPair6443022
public import EFL13.M33Three.ReciprocalTwoBatchPair6444022
public import EFL13.M33Three.ReciprocalTwoBatchPair6443023
public import EFL13.M33Three.ReciprocalTwoBatchPair6444023
public import EFL13.M33Three.ReciprocalTwoBatchPair6443024
public import EFL13.M33Three.ReciprocalTwoBatchPair6444024
public import EFL13.M33Three.ReciprocalTwoBatchPair6443025
public import EFL13.M33Three.ReciprocalTwoBatchPair6444025
public import EFL13.M33Three.ReciprocalTwoBatchPair6443026
public import EFL13.M33Three.ReciprocalTwoBatchPair6444026
public import EFL13.M33Three.ReciprocalTwoBatchPair6443027
public import EFL13.M33Three.ReciprocalTwoBatchPair6444027
public import EFL13.M33Three.ReciprocalTwoBatchPair6443028
public import EFL13.M33Three.ReciprocalTwoBatchPair6444028
public import EFL13.M33Three.ReciprocalTwoBatchPair6443029
public import EFL13.M33Three.ReciprocalTwoBatchPair6444029
public import EFL13.M33Three.ReciprocalTwoBatchPair6443030
public import EFL13.M33Three.ReciprocalTwoBatchPair6444030
public import EFL13.M33Three.ReciprocalTwoBatchPair6443031
public import EFL13.M33Three.ReciprocalTwoBatchPair6444031
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion6C016 : Layer := [[7, 25, 42, 84, 97, 896], [7, 25, 42, 84, 146, 224], [7, 25, 42, 84, 146, 268], [7, 25, 42, 84, 146, 289], [7, 25, 42, 84, 146, 292], [7, 25, 42, 84, 146, 322], [7, 25, 42, 84, 146, 352], [7, 25, 42, 84, 146, 385], [7, 25, 42, 84, 146, 416], [7, 25, 42, 84, 146, 769], [7, 25, 42, 84, 146, 770], [7, 25, 42, 84, 146, 772], [7, 25, 42, 84, 146, 800], [7, 25, 42, 84, 146, 896], [7, 25, 42, 84, 161, 321], [7, 25, 42, 84, 161, 322]]
theorem portion6C016v443 : SepPanel portion6C016 4 4 3 := by
  intro r h
  simp only [portion6C016,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX63016.sep
  · exact PairX63017.sep
  · exact PairX63018.sep
  · exact PairX63019.sep
  · exact PairX63020.sep
  · exact PairX63021.sep
  · exact PairX63022.sep
  · exact PairX63023.sep
  · exact PairX63024.sep
  · exact PairX63025.sep
  · exact PairX63026.sep
  · exact PairX63027.sep
  · exact PairX63028.sep
  · exact PairX63029.sep
  · exact PairX63030.sep
  · exact PairX63031.sep
theorem portion6C016v444 : SepPanel portion6C016 4 4 4 := by
  intro r h
  simp only [portion6C016,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX64016.sep
  · exact PairX64017.sep
  · exact PairX64018.sep
  · exact PairX64019.sep
  · exact PairX64020.sep
  · exact PairX64021.sep
  · exact PairX64022.sep
  · exact PairX64023.sep
  · exact PairX64024.sep
  · exact PairX64025.sep
  · exact PairX64026.sep
  · exact PairX64027.sep
  · exact PairX64028.sep
  · exact PairX64029.sep
  · exact PairX64030.sep
  · exact PairX64031.sep
end EFL13M33Three.QuadNine.Walk10
