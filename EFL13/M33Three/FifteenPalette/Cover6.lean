module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem cover6 : ([part42,part43,part44,part45,part46,part47,part48].flatten.map Prod.fst) =
    (pairings ((List.range' 1 9).erase 7)).map (fun p => (0,7) :: p) := by decide +kernel
end EFL13M33Three.FifteenPalette
