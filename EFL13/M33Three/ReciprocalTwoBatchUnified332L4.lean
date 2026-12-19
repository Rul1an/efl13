module
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4000
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4001
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4002
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4003
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4004
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4005
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4006
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4007
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4008
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4009
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4010
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4011
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4012
public import EFL13.M33Three.ReciprocalTwoBatchMixGridX4013
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
theorem tab332L4 : Panel332 lev4 := by
  intro r h
  simp only [lev4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MixGridX4000.proved
  · exact MixGridX4001.proved
  · exact MixGridX4002.proved
  · exact MixGridX4003.proved
  · exact MixGridX4004.proved
  · exact MixGridX4005.proved
  · exact MixGridX4006.proved
  · exact MixGridX4007.proved
  · exact MixGridX4008.proved
  · exact MixGridX4009.proved
  · exact MixGridX4010.proved
  · exact MixGridX4011.proved
  · exact MixGridX4012.proved
  · exact MixGridX4013.proved
end EFL13M33Three.QuadNine.Walk10
