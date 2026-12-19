module
public import EFL13.M33Three.QuadNineZ700Done
public import EFL13.M33Three.QuadNineZ701Done
public import EFL13.M33Three.QuadNineZ702Done
public import EFL13.M33Three.QuadNineZ703Done
public import EFL13.M33Three.QuadNineZ704Done
public import EFL13.M33Three.QuadNineZ705Done
public import EFL13.M33Three.QuadNineZ706Done
public import EFL13.M33Three.QuadNineZ707Done
public import EFL13.M33Three.QuadNineZ708Done
public import EFL13.M33Three.QuadNineZ709Done
public import EFL13.M33Three.QuadNineZ710Done
public import EFL13.M33Three.QuadNineZ711Done
public import EFL13.M33Three.QuadNineZ712Done
public import EFL13.M33Three.QuadNineZ713Done
public import EFL13.M33Three.QuadNineZ714Done
public import EFL13.M33Three.QuadNineZ715Done
public import EFL13.M33Three.QuadNineZ716Done
public import EFL13.M33Three.QuadNineZ717Done
public import EFL13.M33Three.QuadNineZ718Done
public import EFL13.M33Three.QuadNineZ719Done
public import EFL13.M33Three.QuadNineZ720Done
public import EFL13.M33Three.QuadNineZ721Done
public import EFL13.M33Three.QuadNineZ722Done
public import EFL13.M33Three.QuadNineZ723Done
public import EFL13.M33Three.QuadNineZ724Done
public import EFL13.M33Three.QuadNineZ725Done
public import EFL13.M33Three.QuadNineZ726Done
public import EFL13.M33Three.QuadNineZ727Done
public import EFL13.M33Three.QuadNineZ728Done
public import EFL13.M33Three.QuadNineZ729Done
public import EFL13.M33Three.QuadNineZ730Done
public import EFL13.M33Three.QuadNineZ731Done
public import EFL13.M33Three.QuadNineZ732Done
public import EFL13.M33Three.QuadNineZ733Done
public import EFL13.M33Three.QuadNineZ734Done
public import EFL13.M33Three.QuadNineZ735Done
public import EFL13.M33Three.QuadNineZ736Done
public import EFL13.M33Three.QuadNineZ737Done
public import EFL13.M33Three.QuadNineZ738Done
public import EFL13.M33Three.QuadNineZ739Done
public import EFL13.M33Three.QuadNineZ740Done
public import EFL13.M33Three.QuadNineStage7Y
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL Walk8 EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem Quad.layer7 {F : Finset Line} {L : Line} (S : Quad F L)
    (total : EFL13Geometry.count F 3 = 19) (n : (outer F L).card = 7) :
    Colorable F := by
  apply S.viaStage total n (by decide) (stage7 S)
  intro r h
  simp only [lev7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Stripe3.Z700.solved
  · exact Stripe3.Z701.solved
  · exact Stripe3.Z702.solved
  · exact Stripe3.Z703.solved
  · exact Stripe3.Z704.solved
  · exact Stripe3.Z705.solved
  · exact Stripe3.Z706.solved
  · exact Stripe3.Z707.solved
  · exact Stripe3.Z708.solved
  · exact Stripe3.Z709.solved
  · exact Stripe3.Z710.solved
  · exact Stripe3.Z711.solved
  · exact Stripe3.Z712.solved
  · exact Stripe3.Z713.solved
  · exact Stripe3.Z714.solved
  · exact Stripe3.Z715.solved
  · exact Stripe3.Z716.solved
  · exact Stripe3.Z717.solved
  · exact Stripe3.Z718.solved
  · exact Stripe3.Z719.solved
  · exact Stripe3.Z720.solved
  · exact Stripe3.Z721.solved
  · exact Stripe3.Z722.solved
  · exact Stripe3.Z723.solved
  · exact Stripe3.Z724.solved
  · exact Stripe3.Z725.solved
  · exact Stripe3.Z726.solved
  · exact Stripe3.Z727.solved
  · exact Stripe3.Z728.solved
  · exact Stripe3.Z729.solved
  · exact Stripe3.Z730.solved
  · exact Stripe3.Z731.solved
  · exact Stripe3.Z732.solved
  · exact Stripe3.Z733.solved
  · exact Stripe3.Z734.solved
  · exact Stripe3.Z735.solved
  · exact Stripe3.Z736.solved
  · exact Stripe3.Z737.solved
  · exact Stripe3.Z738.solved
  · exact Stripe3.Z739.solved
  · exact Stripe3.Z740.solved
end EFL13M33Three.QuadNine
