module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineLow41
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
def low410X0 : List Four := [([3, 12, 48, 192], [5], [], []), ([3, 12, 48, 192], [257], [], [])]
def low410 : Shelf := [low410X0]
theorem edge410X0 : Pass 2 0 low410 low41X0 := read [[3582863703552528]] (by decide +kernel)
theorem edge410X1 : Pass 2 0 low410 low41X1 := read [[8086463330923024]] (by decide +kernel)
theorem next410 : Pass 2 0 low410 low41.flatten := combine (rest := [low41X1]) edge410X0 (combine (rest := []) edge410X1 (nil))
end EFL13M33Three.QuadNine.NineRows.Track
