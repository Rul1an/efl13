module
public import EFL13.M33Three.FiveRes63Proof046

@[expose] public section
namespace EFL13M33Three.Vacancy.R63
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {P : Block → Block → Prop} (h : Instance P)
include h

omit h in
theorem done : CoversRows (sys blocks) := by
  apply viaConflicts
  intro Q sym rule bad
  exact Res.contradiction (A:=A Q) (c12156 ⟨sym,rule,bad⟩)
end EFL13M33Three.Vacancy.R63
