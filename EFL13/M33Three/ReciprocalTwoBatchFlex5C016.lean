module
public import EFL13.M33Three.ReciprocalSepJoint
public import EFL13.M33Three.ReciprocalTwoBatchPair5444016
public import EFL13.M33Three.ReciprocalTwoBatchPair5444017
public import EFL13.M33Three.ReciprocalTwoBatchPair5444018
public import EFL13.M33Three.ReciprocalTwoBatchPair5444019
public import EFL13.M33Three.ReciprocalTwoBatchPair5444020
public import EFL13.M33Three.ReciprocalTwoBatchPair5444021
public import EFL13.M33Three.ReciprocalTwoBatchPair5444022
public import EFL13.M33Three.ReciprocalTwoBatchPair5444023
public import EFL13.M33Three.ReciprocalTwoBatchPair5444024
public import EFL13.M33Three.ReciprocalTwoBatchPair5444025
public import EFL13.M33Three.ReciprocalTwoBatchPair5444026
public import EFL13.M33Three.ReciprocalTwoBatchPair5444027
public import EFL13.M33Three.ReciprocalTwoBatchPair5444028
public import EFL13.M33Three.ReciprocalTwoBatchPair5444029
public import EFL13.M33Three.ReciprocalTwoBatchPair5444030
public import EFL13.M33Three.ReciprocalTwoBatchPair5444031
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
def portion5C016 : Layer := [[7, 25, 42, 193, 322], [7, 25, 42, 193, 324], [7, 25, 42, 193, 352], [7, 25, 42, 193, 769], [7, 25, 42, 193, 770], [7, 25, 42, 193, 772], [7, 25, 42, 193, 800], [7, 25, 42, 193, 832], [7, 25, 42, 196, 336], [7, 25, 42, 196, 772], [7, 25, 42, 196, 784], [7, 25, 42, 196, 832], [7, 25, 97, 386, 648], [7, 25, 98, 168, 388], [7, 25, 98, 168, 772], [7, 25, 98, 392, 672]]
theorem portion5C016v444 : SepPanel portion5C016 4 4 4 := by
  intro r h
  simp only [portion5C016,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PairX54016.sep
  · exact PairX54017.sep
  · exact PairX54018.sep
  · exact PairX54019.sep
  · exact PairX54020.sep
  · exact PairX54021.sep
  · exact PairX54022.sep
  · exact PairX54023.sep
  · exact PairX54024.sep
  · exact PairX54025.sep
  · exact PairX54026.sep
  · exact PairX54027.sep
  · exact PairX54028.sep
  · exact PairX54029.sep
  · exact PairX54030.sep
  · exact PairX54031.sep
end EFL13M33Three.QuadNine.Walk10
