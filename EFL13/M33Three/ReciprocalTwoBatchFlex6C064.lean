module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchPair6443064
public import EFL13.M33Three.ReciprocalTwoBatchPair6444064
public import EFL13.M33Three.ReciprocalTwoBatchPair6443065
public import EFL13.M33Three.ReciprocalTwoBatchPair6444065
public import EFL13.M33Three.ReciprocalTwoBatchPair6443066
public import EFL13.M33Three.ReciprocalTwoBatchPair6444066
public import EFL13.M33Three.ReciprocalTwoBatchPair6443067
public import EFL13.M33Three.ReciprocalTwoBatchPair6444067
public import EFL13.M33Three.ReciprocalTwoBatchPair6443068
public import EFL13.M33Three.ReciprocalTwoBatchPair6444068
public import EFL13.M33Three.ReciprocalTwoBatchPair6443069
public import EFL13.M33Three.ReciprocalTwoBatchPair6444069
public import EFL13.M33Three.ReciprocalTwoBatchPair6443070
public import EFL13.M33Three.ReciprocalTwoBatchPair6444070
public import EFL13.M33Three.ReciprocalTwoBatchPair6443071
public import EFL13.M33Three.ReciprocalTwoBatchPair6444071
public import EFL13.M33Three.ReciprocalTwoBatchPair6443072
public import EFL13.M33Three.ReciprocalTwoBatchPair6444072
public import EFL13.M33Three.ReciprocalTwoBatchPair6443073
public import EFL13.M33Three.ReciprocalTwoBatchPair6444073
public import EFL13.M33Three.ReciprocalTwoBatchPair6443074
public import EFL13.M33Three.ReciprocalTwoBatchPair6444074
public import EFL13.M33Three.ReciprocalTwoBatchPair6443075
public import EFL13.M33Three.ReciprocalTwoBatchPair6444075
public import EFL13.M33Three.ReciprocalTwoBatchPair6443076
public import EFL13.M33Three.ReciprocalTwoBatchPair6444076
public import EFL13.M33Three.ReciprocalTwoBatchPair6443077
public import EFL13.M33Three.ReciprocalTwoBatchPair6444077
public import EFL13.M33Three.ReciprocalTwoBatchPair6443078
public import EFL13.M33Three.ReciprocalTwoBatchPair6444078
public import EFL13.M33Three.ReciprocalTwoBatchPair6443079
public import EFL13.M33Three.ReciprocalTwoBatchPair6444079
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion6C064 : Layer := [[7, 25, 42, 84, 386, 704], [7, 25, 42, 84, 416, 704], [7, 25, 42, 97, 385, 642], [7, 25, 42, 97, 385, 644], [7, 25, 42, 97, 386, 644], [7, 25, 42, 97, 386, 648], [7, 25, 42, 97, 386, 656], [7, 25, 42, 97, 388, 656], [7, 25, 42, 193, 322, 584], [7, 25, 42, 193, 322, 648], [7, 25, 42, 193, 322, 656], [7, 25, 42, 193, 322, 784], [7, 25, 42, 193, 324, 656], [7, 25, 42, 193, 324, 776], [7, 25, 42, 193, 324, 784], [7, 25, 42, 193, 324, 800]]
theorem portion6C064v443 : SepPanel portion6C064 4 4 3 := by
  intro r h
  simp only [portion6C064,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX63064.sep
  · exact PairX63065.sep
  · exact PairX63066.sep
  · exact PairX63067.sep
  · exact PairX63068.sep
  · exact PairX63069.sep
  · exact PairX63070.sep
  · exact PairX63071.sep
  · exact PairX63072.sep
  · exact PairX63073.sep
  · exact PairX63074.sep
  · exact PairX63075.sep
  · exact PairX63076.sep
  · exact PairX63077.sep
  · exact PairX63078.sep
  · exact PairX63079.sep
theorem portion6C064v444 : SepPanel portion6C064 4 4 4 := by
  intro r h
  simp only [portion6C064,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX64064.sep
  · exact PairX64065.sep
  · exact PairX64066.sep
  · exact PairX64067.sep
  · exact PairX64068.sep
  · exact PairX64069.sep
  · exact PairX64070.sep
  · exact PairX64071.sep
  · exact PairX64072.sep
  · exact PairX64073.sep
  · exact PairX64074.sep
  · exact PairX64075.sep
  · exact PairX64076.sep
  · exact PairX64077.sep
  · exact PairX64078.sep
  · exact PairX64079.sep
end EFL13M33Three.QuadNine.Walk10
