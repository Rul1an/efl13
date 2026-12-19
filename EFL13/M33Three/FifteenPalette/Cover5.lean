module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem cover5 : ([part35,part36,part37,part38,part39,part40,part41].flatten.map Prod.fst) =
    (pairings ((List.range' 1 9).erase 6)).map (fun p => (0,6) :: p) := by decide +kernel
end EFL13M33Three.FifteenPalette
