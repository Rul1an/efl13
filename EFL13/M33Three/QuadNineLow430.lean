module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineLow43
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
def low430X0 : List Four := [([3, 12, 48, 192], [5, 10, 80], [], []), ([3, 12, 48, 192], [5, 10, 272], [], []), ([3, 12, 48, 192], [5, 18, 40], [], []), ([3, 12, 48, 192], [5, 18, 72], [], []), ([3, 12, 48, 192], [5, 18, 264], [], []), ([3, 12, 48, 192], [5, 18, 320], [], []), ([3, 12, 48, 192], [5, 80, 258], [], [])]
def low430 : Shelf := [low430X0]
theorem edge430X0 : Pass 2 0 low430 low43X0 := read [[3582863703552528]] (by decide +kernel)
theorem edge430X1 : Pass 2 0 low430 low43X1 := read [[8086463330923024]] (by decide +kernel)
theorem edge430X2 : Pass 2 0 low430 low43X2 := read [[12590062958293520]] (by decide +kernel)
theorem edge430X3 : Pass 2 0 low430 low43X3 := read [[17093662585664016]] (by decide +kernel)
theorem edge430X4 : Pass 2 0 low430 low43X4 := read [[21597262213034512]] (by decide +kernel)
theorem edge430X5 : Pass 2 0 low430 low43X5 := read [[26100861840405008]] (by decide +kernel)
theorem edge430X6 : Pass 2 0 low430 low43X6 := read [[30604461467775504]] (by decide +kernel)
theorem next430 : Pass 2 0 low430 low43.flatten := combine (rest := [low43X1,low43X2,low43X3,low43X4,low43X5,low43X6]) edge430X0 (combine (rest := [low43X2,low43X3,low43X4,low43X5,low43X6]) edge430X1 (combine (rest := [low43X3,low43X4,low43X5,low43X6]) edge430X2 (combine (rest := [low43X4,low43X5,low43X6]) edge430X3 (combine (rest := [low43X5,low43X6]) edge430X4 (combine (rest := [low43X6]) edge430X5 (combine (rest := []) edge430X6 (nil)))))))
end EFL13M33Three.QuadNine.NineRows.Track
