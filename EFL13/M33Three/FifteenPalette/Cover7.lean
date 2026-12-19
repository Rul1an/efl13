module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem cover7 : ([part49,part50,part51,part52,part53,part54,part55].flatten.map Prod.fst) =
    (pairings ((List.range' 1 9).erase 8)).map (fun p => (0,8) :: p) := by decide +kernel
end EFL13M33Three.FifteenPalette
