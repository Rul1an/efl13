module
public import EFL13.M33Three.ReciprocalMixJoint
public import EFL13.M33Three.ReciprocalPoolDoneX4544000
public import EFL13.M33Three.ReciprocalPoolDoneX4544001
public import EFL13.M33Three.ReciprocalPoolDoneX4544002
public import EFL13.M33Three.ReciprocalTwoBatchCommon003
public import EFL13.M33Three.ReciprocalTwoBatchCommon004
public import EFL13.M33Three.ReciprocalPoolDoneX4544005
public import EFL13.M33Three.ReciprocalPoolDoneX4544006
public import EFL13.M33Three.ReciprocalPoolDoneX4544007
public import EFL13.M33Three.ReciprocalPoolDoneX4544008
public import EFL13.M33Three.ReciprocalTwoBatchCommon009
public import EFL13.M33Three.ReciprocalPoolDoneX4544010
public import EFL13.M33Three.ReciprocalTwoBatchCommon011
public import EFL13.M33Three.ReciprocalPoolDoneX4544012
public import EFL13.M33Three.ReciprocalTwoBatchCommon013
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
theorem allCommonFour : CommonPanel lev4 := by
  intro r h
  simp only [lev4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keepFull X4544000.verified
  · exact keepFull X4544001.verified
  · exact keepFull X4544002.verified
  · exact CommonX003.cert
  · exact CommonX004.cert
  · exact keepFull X4544005.verified
  · exact keepFull X4544006.verified
  · exact keepFull X4544007.verified
  · exact keepFull X4544008.verified
  · exact CommonX009.cert
  · exact keepFull X4544010.verified
  · exact CommonX011.cert
  · exact keepFull X4544012.verified
  · exact CommonX013.cert
end EFL13M33Three.QuadNine.Walk10
