module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem cover2 : ([part14,part15,part16,part17,part18,part19,part20].flatten.map Prod.fst) =
    (pairings ((List.range' 1 9).erase 3)).map (fun p => (0,3) :: p) := by decide +kernel
end EFL13M33Three.FifteenPalette
