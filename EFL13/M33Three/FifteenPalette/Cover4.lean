module
public import EFL13.M33Three.FifteenPalette.Data
@[expose] public section
namespace EFL13M33Three.FifteenPalette
open EFL13M33Three.NineMatch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem cover4 : ([part28,part29,part30,part31,part32,part33,part34].flatten.map Prod.fst) =
    (pairings ((List.range' 1 9).erase 5)).map (fun p => (0,5) :: p) := by decide +kernel
end EFL13M33Three.FifteenPalette
