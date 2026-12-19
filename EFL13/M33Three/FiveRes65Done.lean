module
public import EFL13.M33Three.FiveRes65Proof0502

@[expose] public section
namespace EFL13M33Three.Vacancy.R65
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {R : Rows} (h : Case R)
include h
omit h in
theorem done : CoversRows (sys blocks) := by
  apply sufficient leftWord rightWord 2 61
  intro T H
  exact Res.contradiction (A:=A T) (c118965 H)
end EFL13M33Three.Vacancy.R65
