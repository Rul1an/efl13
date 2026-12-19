module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem cover8 : ([part56,part57,part58,part59,part60,part61,part62].flatten.map Prod.fst) =
    (pairings ((List.range' 1 9).erase 9)).map (fun p => (0,9) :: p) := by decide +kernel
end EFL13M33Three.FifteenPalette
