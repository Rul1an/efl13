module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineLow32
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
def low320X0 : List Four := [([3, 12, 48], [5, 10], [], []), ([3, 12, 48], [5, 18], [], []), ([3, 12, 48], [5, 66], [], []), ([3, 12, 48], [5, 80], [], []), ([3, 12, 48], [5, 192], [], []), ([3, 12, 48], [65, 130], [], []), ([3, 12, 48], [65, 132], [], []), ([3, 12, 48], [65, 384], [], [])]
def low320 : Shelf := [low320X0]
theorem edge320X0 : Pass 2 0 low320 low32X0 := read [[3582863703552528]] (by decide +kernel)
theorem edge320X1 : Pass 2 0 low320 low32X1 := read [[8086463330923024]] (by decide +kernel)
theorem edge320X2 : Pass 2 0 low320 low32X2 := read [[12590062958293520]] (by decide +kernel)
theorem edge320X3 : Pass 2 0 low320 low32X3 := read [[17093662585664016]] (by decide +kernel)
theorem edge320X4 : Pass 2 0 low320 low32X4 := read [[21597262213034512]] (by decide +kernel)
theorem edge320X5 : Pass 2 0 low320 low32X5 := read [[26100861840405008]] (by decide +kernel)
theorem edge320X6 : Pass 2 0 low320 low32X6 := read [[30604461467775504]] (by decide +kernel)
theorem edge320X7 : Pass 2 0 low320 low32X7 := read [[35108061095146000]] (by decide +kernel)
theorem next320 : Pass 2 0 low320 low32.flatten := combine (rest := [low32X1,low32X2,low32X3,low32X4,low32X5,low32X6,low32X7]) edge320X0 (combine (rest := [low32X2,low32X3,low32X4,low32X5,low32X6,low32X7]) edge320X1 (combine (rest := [low32X3,low32X4,low32X5,low32X6,low32X7]) edge320X2 (combine (rest := [low32X4,low32X5,low32X6,low32X7]) edge320X3 (combine (rest := [low32X5,low32X6,low32X7]) edge320X4 (combine (rest := [low32X6,low32X7]) edge320X5 (combine (rest := [low32X7]) edge320X6 (combine (rest := []) edge320X7 (nil))))))))
end EFL13M33Three.QuadNine.NineRows.Track
