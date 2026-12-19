module
public import EFL13.M33Three.FiveRes62Proof052

@[expose] public section
namespace EFL13M33Three.Vacancy.R62
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable {P : Block → Block → Prop} (h : Instance P)
include h

omit h in
theorem done : CoversRows (sys blocks) := by
  apply viaConflicts
  intro Q sym rule bad
  exact Res.contradiction (A:=A Q) (c12291 ⟨sym,rule,bad⟩)
end EFL13M33Three.Vacancy.R62
