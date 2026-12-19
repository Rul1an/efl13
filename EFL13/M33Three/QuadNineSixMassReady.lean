module
public import EFL13.M33Three.QuadNineMassSix00Ready
public import EFL13.M33Three.QuadNineMassSix01Ready
public import EFL13.M33Three.QuadNineMassSix02Ready
public import EFL13.M33Three.QuadNineMassSix03Ready
public import EFL13.M33Three.QuadNineMassSix04Ready
public import EFL13.M33Three.QuadNineMassSix05Ready
public import EFL13.M33Three.QuadNineMassSix06Ready
public import EFL13.M33Three.QuadNineMassSix07Ready
public import EFL13.M33Three.QuadNineMassSix08Ready
public import EFL13.M33Three.QuadNineMassSix09Ready
public import EFL13.M33Three.QuadNineMassSix10Ready
public import EFL13.M33Three.QuadNineMassSix11Ready
public import EFL13.M33Three.QuadNineMassSix12Ready
public import EFL13.M33Three.QuadNineMassSix13Ready
public import EFL13.M33Three.QuadNineMassSix14Ready
public import EFL13.M33Three.QuadNineMassSix15Ready
public import EFL13.M33Three.QuadNineMassSix16Ready
public import EFL13.M33Three.QuadNineMassSix17Ready
public import EFL13.M33Three.QuadNineMassSix18Ready
public import EFL13.M33Three.QuadNineMassSix19Ready
public import EFL13.M33Three.QuadNineMassSix20Ready
public import EFL13.M33Three.QuadNineMassSix21Ready
public import EFL13.M33Three.QuadNineMassSix22Ready
public import EFL13.M33Three.QuadNineMassSix23Ready
public import EFL13.M33Three.QuadNineMassSix24Ready
public import EFL13.M33Three.QuadNineMassSix25Ready
public import EFL13.M33Three.QuadNineMassSix26Ready
public import EFL13.M33Three.QuadNineMassSix27Ready
public import EFL13.M33Three.QuadNineMassSix28Ready
public import EFL13.M33Three.QuadNineMassSix29Ready
public import EFL13.M33Three.QuadNineMassSix30Ready
public import EFL13.M33Three.QuadNineMassSix31Ready
public import EFL13.M33Three.QuadNineMassSix32Ready
public import EFL13.M33Three.QuadNineMassSix33Ready
public import EFL13.M33Three.QuadNineSixLift
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion Walk8
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem sixMassReady : SixMass := by
  intro t h
  simp only [lev6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Stripe3.MassSix00.solved
  · exact Stripe3.MassSix01.solved
  · exact Stripe3.MassSix02.solved
  · exact Stripe3.MassSix03.solved
  · exact Stripe3.MassSix04.solved
  · exact Stripe3.MassSix05.solved
  · exact Stripe3.MassSix06.solved
  · exact Stripe3.MassSix07.solved
  · exact Stripe3.MassSix08.solved
  · exact Stripe3.MassSix09.solved
  · exact Stripe3.MassSix10.solved
  · exact Stripe3.MassSix11.solved
  · exact Stripe3.MassSix12.solved
  · exact Stripe3.MassSix13.solved
  · exact Stripe3.MassSix14.solved
  · exact Stripe3.MassSix15.solved
  · exact Stripe3.MassSix16.solved
  · exact Stripe3.MassSix17.solved
  · exact Stripe3.MassSix18.solved
  · exact Stripe3.MassSix19.solved
  · exact Stripe3.MassSix20.solved
  · exact Stripe3.MassSix21.solved
  · exact Stripe3.MassSix22.solved
  · exact Stripe3.MassSix23.solved
  · exact Stripe3.MassSix24.solved
  · exact Stripe3.MassSix25.solved
  · exact Stripe3.MassSix26.solved
  · exact Stripe3.MassSix27.solved
  · exact Stripe3.MassSix28.solved
  · exact Stripe3.MassSix29.solved
  · exact Stripe3.MassSix30.solved
  · exact Stripe3.MassSix31.solved
  · exact Stripe3.MassSix32.solved
  · exact Stripe3.MassSix33.solved

theorem Quad.sixAtEighteenDirect {F : Family} {L : Line} (S : Quad F L)
    (total : count F 3 = 18) (n : (outer F L).card = 6) : Colorable F :=
  S.sixAtEighteen total n sixMassReady
end EFL13M33Three.QuadNine
