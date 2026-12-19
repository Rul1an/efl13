module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem cover3 : ([part21,part22,part23,part24,part25,part26,part27].flatten.map Prod.fst) =
    (pairings ((List.range' 1 9).erase 4)).map (fun p => (0,4) :: p) := by decide +kernel
end EFL13M33Three.FifteenPalette
