module
public import EFL13.M33Three.ReciprocalTwoBatchSlimEnd
public import EFL13.M33Three.ReciprocalTwoBatchPaschRep
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452001
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452002
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452003
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452004
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452005
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452006
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452007
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452008
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452009
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452010
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452011
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452012
public import EFL13.M33Three.ReciprocalTwoBatchSlimX4452013
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
theorem layerSlim4452 : SlimPanel lev4 5 5 := by
  intro r h
  simp only [lev4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paschRep
  · exact SlimX4452001.solved
  · exact SlimX4452002.solved
  · exact SlimX4452003.solved
  · exact SlimX4452004.solved
  · exact SlimX4452005.solved
  · exact SlimX4452006.solved
  · exact SlimX4452007.solved
  · exact SlimX4452008.solved
  · exact SlimX4452009.solved
  · exact SlimX4452010.solved
  · exact SlimX4452011.solved
  · exact SlimX4452012.solved
  · exact SlimX4452013.solved
end EFL13M33Three.QuadNine.Walk10
