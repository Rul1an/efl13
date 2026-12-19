module
public import EFL13.M33Three.QuadNineCliqueCore
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL Clique EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
abbrev Four := Rep × Rep × Rep × Rep
def named (q : Four) : Fin 4 → Family := ![base q.1,base q.2.1,base q.2.2.1,base q.2.2.2]
def Direct (q : Four) := Paintable 12 (completion (model (named q)))
theorem viaDirect (q : Four) (s : List ℕ) (c : Fin 12 → List ℕ)
    (eq : model (named q) = base s) (h : ValidK s c) : Direct q := by
  unfold Direct
  rw [eq]
  exact exactK c h
end EFL13M33Three.QuadNine.NineRows
