module
public import EFL13.M33Three.ReciprocalTwoBatchWide17
public import EFL13.M33Three.ReciprocalTwoBatchWideX2224000
public import EFL13.M33Three.ReciprocalTwoBatchWideX2224001
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
theorem layerWide2224 : twinPanel lev2 := by
  intro r h
  simp only [lev2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact WideX2224000.solved
  · exact WideX2224001.solved
end EFL13M33Three.QuadNine.Walk10
