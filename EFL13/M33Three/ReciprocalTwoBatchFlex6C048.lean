module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchPair6443048
public import EFL13.M33Three.ReciprocalTwoBatchPair6444048
public import EFL13.M33Three.ReciprocalTwoBatchPair6443049
public import EFL13.M33Three.ReciprocalTwoBatchPair6444049
public import EFL13.M33Three.ReciprocalTwoBatchPair6443050
public import EFL13.M33Three.ReciprocalTwoBatchPair6444050
public import EFL13.M33Three.ReciprocalTwoBatchPair6443051
public import EFL13.M33Three.ReciprocalTwoBatchPair6444051
public import EFL13.M33Three.ReciprocalTwoBatchPair6443052
public import EFL13.M33Three.ReciprocalTwoBatchPair6444052
public import EFL13.M33Three.ReciprocalTwoBatchPair6443053
public import EFL13.M33Three.ReciprocalTwoBatchPair6444053
public import EFL13.M33Three.ReciprocalTwoBatchPair6443054
public import EFL13.M33Three.ReciprocalTwoBatchPair6444054
public import EFL13.M33Three.ReciprocalTwoBatchPair6443055
public import EFL13.M33Three.ReciprocalTwoBatchPair6444055
public import EFL13.M33Three.ReciprocalTwoBatchPair6443056
public import EFL13.M33Three.ReciprocalTwoBatchPair6444056
public import EFL13.M33Three.ReciprocalTwoBatchPair6443057
public import EFL13.M33Three.ReciprocalTwoBatchPair6444057
public import EFL13.M33Three.ReciprocalTwoBatchPair6443058
public import EFL13.M33Three.ReciprocalTwoBatchPair6444058
public import EFL13.M33Three.ReciprocalTwoBatchPair6443059
public import EFL13.M33Three.ReciprocalTwoBatchPair6444059
public import EFL13.M33Three.ReciprocalTwoBatchPair6443060
public import EFL13.M33Three.ReciprocalTwoBatchPair6444060
public import EFL13.M33Three.ReciprocalTwoBatchPair6443061
public import EFL13.M33Three.ReciprocalTwoBatchPair6444061
public import EFL13.M33Three.ReciprocalTwoBatchPair6443062
public import EFL13.M33Three.ReciprocalTwoBatchPair6444062
public import EFL13.M33Three.ReciprocalTwoBatchPair6443063
public import EFL13.M33Three.ReciprocalTwoBatchPair6444063
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion6C048 : Layer := [[7, 25, 42, 84, 194, 770], [7, 25, 42, 84, 194, 776], [7, 25, 42, 84, 194, 784], [7, 25, 42, 84, 194, 800], [7, 25, 42, 84, 224, 385], [7, 25, 42, 84, 224, 386], [7, 25, 42, 84, 224, 769], [7, 25, 42, 84, 224, 770], [7, 25, 42, 84, 224, 800], [7, 25, 42, 84, 224, 896], [7, 25, 42, 84, 385, 642], [7, 25, 42, 84, 385, 672], [7, 25, 42, 84, 386, 644], [7, 25, 42, 84, 386, 648], [7, 25, 42, 84, 386, 656], [7, 25, 42, 84, 386, 672]]
theorem portion6C048v443 : SepPanel portion6C048 4 4 3 := by
  intro r h
  simp only [portion6C048,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX63048.sep
  · exact PairX63049.sep
  · exact PairX63050.sep
  · exact PairX63051.sep
  · exact PairX63052.sep
  · exact PairX63053.sep
  · exact PairX63054.sep
  · exact PairX63055.sep
  · exact PairX63056.sep
  · exact PairX63057.sep
  · exact PairX63058.sep
  · exact PairX63059.sep
  · exact PairX63060.sep
  · exact PairX63061.sep
  · exact PairX63062.sep
  · exact PairX63063.sep
theorem portion6C048v444 : SepPanel portion6C048 4 4 4 := by
  intro r h
  simp only [portion6C048,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX64048.sep
  · exact PairX64049.sep
  · exact PairX64050.sep
  · exact PairX64051.sep
  · exact PairX64052.sep
  · exact PairX64053.sep
  · exact PairX64054.sep
  · exact PairX64055.sep
  · exact PairX64056.sep
  · exact PairX64057.sep
  · exact PairX64058.sep
  · exact PairX64059.sep
  · exact PairX64060.sep
  · exact PairX64061.sep
  · exact PairX64062.sep
  · exact PairX64063.sep
end EFL13M33Three.QuadNine.Walk10
