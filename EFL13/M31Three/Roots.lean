module
public import EFL13.M31Three.Cores00
public import EFL13.M31Three.Cores01
public import EFL13.M31Three.Cores02
public import EFL13.M31Three.Cores03
public import EFL13.M31Three.Cores04
public import EFL13.M31Three.Cores05
public import EFL13.M31Three.Cores06
public import EFL13.M31Three.Cores07
public import EFL13.M31Three.Cores08
public import EFL13.M31Three.Cores09
public import EFL13.M31Three.Cores10
public import EFL13.M31Three.Cores11
public import EFL13.M31Three.Cores12
@[expose] public section
namespace EFLM31Three
attribute [local instance 2500] Finset.decidableDforallFinset
open EFLRestColours EFLM36Census EFLM31Three EFLM36Star
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem census_roots : ∀ k ∈ List.range 13, ∀ ds ∈ coreDegrees k, Root Models.atlas ds := by
  apply mem_every
  exact ⟨Cores00.covers,Cores01.covers,Cores02.covers,Cores03.covers,Cores04.covers,Cores05.covers,Cores06.covers,Cores07.covers,Cores08.covers,Cores09.covers,Cores10.covers,Cores11.covers,Cores12.covers,True.intro⟩
end EFLM31Three
