module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchPair6443032
public import EFL13.M33Three.ReciprocalTwoBatchPair6444032
public import EFL13.M33Three.ReciprocalTwoBatchPair6443033
public import EFL13.M33Three.ReciprocalTwoBatchPair6444033
public import EFL13.M33Three.ReciprocalTwoBatchPair6443034
public import EFL13.M33Three.ReciprocalTwoBatchPair6444034
public import EFL13.M33Three.ReciprocalTwoBatchPair6443035
public import EFL13.M33Three.ReciprocalTwoBatchPair6444035
public import EFL13.M33Three.ReciprocalTwoBatchPair6443036
public import EFL13.M33Three.ReciprocalTwoBatchPair6444036
public import EFL13.M33Three.ReciprocalTwoBatchPair6443037
public import EFL13.M33Three.ReciprocalTwoBatchPair6444037
public import EFL13.M33Three.ReciprocalTwoBatchPair6443038
public import EFL13.M33Three.ReciprocalTwoBatchPair6444038
public import EFL13.M33Three.ReciprocalTwoBatchPair6443039
public import EFL13.M33Three.ReciprocalTwoBatchPair6444039
public import EFL13.M33Three.ReciprocalTwoBatchPair6443040
public import EFL13.M33Three.ReciprocalTwoBatchPair6444040
public import EFL13.M33Three.ReciprocalTwoBatchPair6443041
public import EFL13.M33Three.ReciprocalTwoBatchPair6444041
public import EFL13.M33Three.ReciprocalTwoBatchPair6443042
public import EFL13.M33Three.ReciprocalTwoBatchPair6444042
public import EFL13.M33Three.ReciprocalTwoBatchPair6443043
public import EFL13.M33Three.ReciprocalTwoBatchPair6444043
public import EFL13.M33Three.ReciprocalTwoBatchPair6443044
public import EFL13.M33Three.ReciprocalTwoBatchPair6444044
public import EFL13.M33Three.ReciprocalTwoBatchPair6443045
public import EFL13.M33Three.ReciprocalTwoBatchPair6444045
public import EFL13.M33Three.ReciprocalTwoBatchPair6443046
public import EFL13.M33Three.ReciprocalTwoBatchPair6444046
public import EFL13.M33Three.ReciprocalTwoBatchPair6443047
public import EFL13.M33Three.ReciprocalTwoBatchPair6444047
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion6C032 : Layer := [[7, 25, 42, 84, 161, 352], [7, 25, 42, 84, 161, 388], [7, 25, 42, 84, 161, 448], [7, 25, 42, 84, 161, 769], [7, 25, 42, 84, 161, 770], [7, 25, 42, 84, 161, 772], [7, 25, 42, 84, 161, 800], [7, 25, 42, 84, 161, 832], [7, 25, 42, 84, 161, 896], [7, 25, 42, 84, 176, 194], [7, 25, 42, 84, 194, 304], [7, 25, 42, 84, 194, 328], [7, 25, 42, 84, 194, 385], [7, 25, 42, 84, 194, 392], [7, 25, 42, 84, 194, 416], [7, 25, 42, 84, 194, 769]]
theorem portion6C032v443 : SepPanel portion6C032 4 4 3 := by
  intro r h
  simp only [portion6C032,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX63032.sep
  · exact PairX63033.sep
  · exact PairX63034.sep
  · exact PairX63035.sep
  · exact PairX63036.sep
  · exact PairX63037.sep
  · exact PairX63038.sep
  · exact PairX63039.sep
  · exact PairX63040.sep
  · exact PairX63041.sep
  · exact PairX63042.sep
  · exact PairX63043.sep
  · exact PairX63044.sep
  · exact PairX63045.sep
  · exact PairX63046.sep
  · exact PairX63047.sep
theorem portion6C032v444 : SepPanel portion6C032 4 4 4 := by
  intro r h
  simp only [portion6C032,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX64032.sep
  · exact PairX64033.sep
  · exact PairX64034.sep
  · exact PairX64035.sep
  · exact PairX64036.sep
  · exact PairX64037.sep
  · exact PairX64038.sep
  · exact PairX64039.sep
  · exact PairX64040.sep
  · exact PairX64041.sep
  · exact PairX64042.sep
  · exact PairX64043.sep
  · exact PairX64044.sep
  · exact PairX64045.sep
  · exact PairX64046.sep
  · exact PairX64047.sep
end EFL13M33Three.QuadNine.Walk10
