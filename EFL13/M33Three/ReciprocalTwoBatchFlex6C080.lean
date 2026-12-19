module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchPair6443080
public import EFL13.M33Three.ReciprocalTwoBatchPair6444080
public import EFL13.M33Three.ReciprocalTwoBatchPair6443081
public import EFL13.M33Three.ReciprocalTwoBatchPair6444081
public import EFL13.M33Three.ReciprocalTwoBatchPair6443082
public import EFL13.M33Three.ReciprocalTwoBatchPair6444082
public import EFL13.M33Three.ReciprocalTwoBatchPair6443083
public import EFL13.M33Three.ReciprocalTwoBatchPair6444083
public import EFL13.M33Three.ReciprocalTwoBatchPair6443084
public import EFL13.M33Three.ReciprocalTwoBatchPair6444084
public import EFL13.M33Three.ReciprocalTwoBatchPair6443085
public import EFL13.M33Three.ReciprocalTwoBatchPair6444085
public import EFL13.M33Three.ReciprocalTwoBatchPair6443086
public import EFL13.M33Three.ReciprocalTwoBatchPair6444086
public import EFL13.M33Three.ReciprocalTwoBatchPair6443087
public import EFL13.M33Three.ReciprocalTwoBatchPair6444087
public import EFL13.M33Three.ReciprocalTwoBatchPair6443088
public import EFL13.M33Three.ReciprocalTwoBatchPair6444088
public import EFL13.M33Three.ReciprocalTwoBatchPair6443089
public import EFL13.M33Three.ReciprocalTwoBatchPair6444089
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion6C080 : Layer := [[7, 25, 42, 193, 352, 672], [7, 25, 42, 193, 352, 769], [7, 25, 42, 193, 352, 772], [7, 25, 42, 193, 352, 896], [7, 25, 42, 196, 336, 416], [7, 25, 42, 196, 336, 608], [7, 25, 42, 196, 336, 672], [7, 25, 42, 196, 336, 896], [7, 25, 98, 168, 336, 388], [7, 25, 98, 168, 388, 592]]
theorem portion6C080v443 : SepPanel portion6C080 4 4 3 := by
  intro r h
  simp only [portion6C080,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX63080.sep
  · exact PairX63081.sep
  · exact PairX63082.sep
  · exact PairX63083.sep
  · exact PairX63084.sep
  · exact PairX63085.sep
  · exact PairX63086.sep
  · exact PairX63087.sep
  · exact PairX63088.sep
  · exact PairX63089.sep
theorem portion6C080v444 : SepPanel portion6C080 4 4 4 := by
  intro r h
  simp only [portion6C080,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX64080.sep
  · exact PairX64081.sep
  · exact PairX64082.sep
  · exact PairX64083.sep
  · exact PairX64084.sep
  · exact PairX64085.sep
  · exact PairX64086.sep
  · exact PairX64087.sep
  · exact PairX64088.sep
  · exact PairX64089.sep
end EFL13M33Three.QuadNine.Walk10
