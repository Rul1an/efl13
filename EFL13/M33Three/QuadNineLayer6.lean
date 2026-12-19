module
public import EFL13.M33Three.QuadNineZ600Done
public import EFL13.M33Three.QuadNineZ601Done
public import EFL13.M33Three.QuadNineZ602Done
public import EFL13.M33Three.QuadNineZ603Done
public import EFL13.M33Three.QuadNineZ604Done
public import EFL13.M33Three.QuadNineZ605Done
public import EFL13.M33Three.QuadNineZ606Done
public import EFL13.M33Three.QuadNineZ607Done
public import EFL13.M33Three.QuadNineZ608Done
public import EFL13.M33Three.QuadNineZ609Done
public import EFL13.M33Three.QuadNineZ610Done
public import EFL13.M33Three.QuadNineZ611Done
public import EFL13.M33Three.QuadNineZ612Done
public import EFL13.M33Three.QuadNineZ613Done
public import EFL13.M33Three.QuadNineZ614Done
public import EFL13.M33Three.QuadNineZ615Done
public import EFL13.M33Three.QuadNineZ616Done
public import EFL13.M33Three.QuadNineZ617Done
public import EFL13.M33Three.QuadNineZ618Done
public import EFL13.M33Three.QuadNineZ619Done
public import EFL13.M33Three.QuadNineZ620Done
public import EFL13.M33Three.QuadNineZ621Done
public import EFL13.M33Three.QuadNineZ622Done
public import EFL13.M33Three.QuadNineZ623Done
public import EFL13.M33Three.QuadNineZ624Done
public import EFL13.M33Three.QuadNineZ625Done
public import EFL13.M33Three.QuadNineZ626Done
public import EFL13.M33Three.QuadNineZ627Done
public import EFL13.M33Three.QuadNineZ628Done
public import EFL13.M33Three.QuadNineZ629Done
public import EFL13.M33Three.QuadNineZ630Done
public import EFL13.M33Three.QuadNineZ631Done
public import EFL13.M33Three.QuadNineZ632Done
public import EFL13.M33Three.QuadNineZ633Done
public import EFL13.M33Three.QuadNineStage6Y
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL Walk8 EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem Quad.layer6 {F : Finset Line} {L : Line} (S : Quad F L)
    (total : EFL13Geometry.count F 3 = 19) (n : (outer F L).card = 6) :
    Colorable F := by
  apply S.viaStage total n (by decide) (stage6 S)
  intro r h
  simp only [lev6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Stripe3.Z600.solved
  · exact Stripe3.Z601.solved
  · exact Stripe3.Z602.solved
  · exact Stripe3.Z603.solved
  · exact Stripe3.Z604.solved
  · exact Stripe3.Z605.solved
  · exact Stripe3.Z606.solved
  · exact Stripe3.Z607.solved
  · exact Stripe3.Z608.solved
  · exact Stripe3.Z609.solved
  · exact Stripe3.Z610.solved
  · exact Stripe3.Z611.solved
  · exact Stripe3.Z612.solved
  · exact Stripe3.Z613.solved
  · exact Stripe3.Z614.solved
  · exact Stripe3.Z615.solved
  · exact Stripe3.Z616.solved
  · exact Stripe3.Z617.solved
  · exact Stripe3.Z618.solved
  · exact Stripe3.Z619.solved
  · exact Stripe3.Z620.solved
  · exact Stripe3.Z621.solved
  · exact Stripe3.Z622.solved
  · exact Stripe3.Z623.solved
  · exact Stripe3.Z624.solved
  · exact Stripe3.Z625.solved
  · exact Stripe3.Z626.solved
  · exact Stripe3.Z627.solved
  · exact Stripe3.Z628.solved
  · exact Stripe3.Z629.solved
  · exact Stripe3.Z630.solved
  · exact Stripe3.Z631.solved
  · exact Stripe3.Z632.solved
  · exact Stripe3.Z633.solved
end EFL13M33Three.QuadNine
