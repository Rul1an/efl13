module
public import EFL13.M33Three.ReciprocalStage4
public import EFL13.M33Three.ReciprocalSimpleX4555000
public import EFL13.M33Three.ReciprocalDoneX4555001
public import EFL13.M33Three.ReciprocalDoneX4555002
public import EFL13.M33Three.ReciprocalDoneX4555003
public import EFL13.M33Three.ReciprocalDoneX4555004
public import EFL13.M33Three.ReciprocalDoneX4555005
public import EFL13.M33Three.ReciprocalEmpty5
public import EFL13.M33Three.ReciprocalDoneX4555007
public import EFL13.M33Three.ReciprocalDoneX4555008
public import EFL13.M33Three.ReciprocalDoneX4555009
public import EFL13.M33Three.ReciprocalDoneX4555010
public import EFL13.M33Three.ReciprocalDoneX4555011
public import EFL13.M33Three.ReciprocalDoneX4555012
public import EFL13.M33Three.ReciprocalDoneX4555013
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 3200000
theorem panel555 : Panel lev4 5 5 5 := by
  intro r h
  simp only [lev4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact X4555000.verified
  · exact X4555001.verified
  · exact X4555002.verified
  · exact X4555003.verified
  · exact X4555004.verified
  · exact X4555005.verified
  · exact Forbid.Size5.e4555006
  · exact X4555007.verified
  · exact X4555008.verified
  · exact X4555009.verified
  · exact X4555010.verified
  · exact X4555011.verified
  · exact X4555012.verified
  · exact X4555013.verified
end EFL13M33Three.QuadNine.Walk10
