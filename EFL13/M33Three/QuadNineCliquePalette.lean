module
public import EFL13.M33Three.QuadNineCliqueMap
public import EFL13.M33Three.QuadNineCliquePaint
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace Clique
def spine (b : Bool) : List ℕ :=
  if b then [7680,529,546,580,896,1027,1036,2053,2058,4105,4102] else [7680,529,546,580,648,1027,1036,2053,2058,4105,4102]
def table (b : Bool) : Fin 12 → List ℕ :=
  if b then ![[257,546,1036,2112,4224],[258,520,1040,2053,4128],[18,260,1088,2176,4105],[48,192,264,7680],[40,65,130,272],[80,132,288],[36,144,320],[24,33,66,896],[20,129,1056,2058,4160],[136,580,1280,2080,4112],[96,529,1152,2304,4102],[72,160,1027,2064,4352]] else ![[257,546,1036,2112,4224],[258,648,1040,2053,4128],[18,260,1088,2176,4105],[48,192,264,7680],[40,65,130,272],[80,132,288],[36,144,320],[24,33,66,384],[20,129,768,1056,2058,4160],[580,1280,2080,4112],[96,529,1152,2304,4102],[72,160,1027,2064,4352]]

theorem palette (b : Bool) : Paintable 12 (completion (layout b)) := by
  have eq : layout b = base (spine b) := by cases b <;> decide +kernel
  rw [eq]
  apply exactK (table b)
  unfold ValidK
  cases b <;> decide +kernel

theorem lost : ¬ ValidK (spine false) (fun i : Fin 12 =>
    if i = 0 then (table false i).tail else table false i) := by
  unfold ValidK
  decide +kernel
end Clique
end EFL13M33Three.QuadNine
