module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem cover1 : ([part07,part08,part09,part10,part11,part12,part13].flatten.map Prod.fst) =
    (pairings ((List.range' 1 9).erase 2)).map (fun p => (0,2) :: p) := by decide +kernel
end EFL13M33Three.FifteenPalette
