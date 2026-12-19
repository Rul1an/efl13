module
public import EFL13.M33Three.ReciprocalEmpty5
public import EFL13.M33Three.ReciprocalCut
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Forbid.Size5
set_option maxHeartbeats 3200000
theorem e4553006 : Entry [7, 25, 97, 385] 5 5 3 :=
  single (obstruction (idx := 0) (roots := [7, 25, 97, 385]) (exceptions := [513])
    hit (by decide +kernel) (by decide +kernel))
theorem e6533000 : Entry [7, 25, 42, 52, 82, 97] 5 3 3 :=
  empty (obstruction (idx := 3) (roots := [7, 25, 42, 52, 82, 97]) (exceptions := [])
    hit (by decide +kernel) (by decide +kernel))
theorem e7433000 : Entry [7, 25, 42, 52, 76, 82, 97] 4 3 3 :=
  empty (cut (exceptions := []) three small (by decide +kernel))
end EFL13M33Three.QuadNine.Walk10.Forbid.Size5
