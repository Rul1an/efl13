module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineLow42
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
def low420X0 : List Four := [([3, 12, 48, 192], [5, 10], [], []), ([3, 12, 48, 192], [5, 18], [], []), ([3, 12, 48, 192], [5, 80], [], []), ([3, 12, 48, 192], [5, 258], [], []), ([3, 12, 48, 192], [5, 272], [], [])]
def low420 : Shelf := [low420X0]
theorem edge420X0 : Pass 2 0 low420 low42X0 := read [[3582863703552528]] (by decide +kernel)
theorem edge420X1 : Pass 2 0 low420 low42X1 := read [[8086463330923024]] (by decide +kernel)
theorem edge420X2 : Pass 2 0 low420 low42X2 := read [[12590062958293520]] (by decide +kernel)
theorem edge420X3 : Pass 2 0 low420 low42X3 := read [[17093662585664016]] (by decide +kernel)
theorem edge420X4 : Pass 2 0 low420 low42X4 := read [[21597262213034512]] (by decide +kernel)
theorem next420 : Pass 2 0 low420 low42.flatten := combine (rest := [low42X1,low42X2,low42X3,low42X4]) edge420X0 (combine (rest := [low42X2,low42X3,low42X4]) edge420X1 (combine (rest := [low42X3,low42X4]) edge420X2 (combine (rest := [low42X4]) edge420X3 (combine (rest := []) edge420X4 (nil)))))
end EFL13M33Three.QuadNine.NineRows.Track
