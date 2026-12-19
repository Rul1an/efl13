module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem cover0 : ([part00,part01,part02,part03,part04,part05,part06].flatten.map Prod.fst) =
    (pairings ((List.range' 1 9).erase 1)).map (fun p => (0,1) :: p) := by decide +kernel
end EFL13M33Three.FifteenPalette
