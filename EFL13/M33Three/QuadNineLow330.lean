module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineLow33
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows.Track
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
def low330X0 : List Four := [([3, 12, 48], [5, 10, 80], [], []), ([3, 12, 48], [5, 10, 192], [], []), ([3, 12, 48], [5, 18, 40], [], []), ([3, 12, 48], [5, 18, 72], [], []), ([3, 12, 48], [5, 18, 192], [], []), ([3, 12, 48], [5, 66, 144], [], []), ([3, 12, 48], [5, 66, 384], [], []), ([3, 12, 48], [5, 80, 160], [], [])]
def low330X1 : List Four := [([3, 12, 48], [5, 80, 384], [], []), ([3, 12, 48], [65, 132, 272], [], [])]
def low330 : Shelf := [low330X0,low330X1]
theorem edge330X0 : Pass 2 0 low330 low33X0 := read [[3582863703552528]] (by decide +kernel)
theorem edge330X1 : Pass 2 0 low330 low33X1 := read [[8086463330923024]] (by decide +kernel)
theorem edge330X2 : Pass 2 0 low330 low33X2 := read [[12590062958293520]] (by decide +kernel)
theorem edge330X3 : Pass 2 0 low330 low33X3 := read [[17093662585664016]] (by decide +kernel)
theorem edge330X4 : Pass 2 0 low330 low33X4 := read [[21597262213034512]] (by decide +kernel)
theorem edge330X5 : Pass 2 0 low330 low33X5 := read [[26100861840405008]] (by decide +kernel)
theorem edge330X6 : Pass 2 0 low330 low33X6 := read [[30604461467775504]] (by decide +kernel)
theorem edge330X7 : Pass 2 0 low330 low33X7 := read [[35108061095146000]] (by decide +kernel)
theorem edge330X8 : Pass 2 0 low330 low33X8 := read [[291813239855264272]] (by decide +kernel)
theorem edge330X9 : Pass 2 0 low330 low33X9 := read [[296316839482634768]] (by decide +kernel)
theorem next330 : Pass 2 0 low330 low33.flatten := combine (rest := [low33X1,low33X2,low33X3,low33X4,low33X5,low33X6,low33X7,low33X8,low33X9]) edge330X0 (combine (rest := [low33X2,low33X3,low33X4,low33X5,low33X6,low33X7,low33X8,low33X9]) edge330X1 (combine (rest := [low33X3,low33X4,low33X5,low33X6,low33X7,low33X8,low33X9]) edge330X2 (combine (rest := [low33X4,low33X5,low33X6,low33X7,low33X8,low33X9]) edge330X3 (combine (rest := [low33X5,low33X6,low33X7,low33X8,low33X9]) edge330X4 (combine (rest := [low33X6,low33X7,low33X8,low33X9]) edge330X5 (combine (rest := [low33X7,low33X8,low33X9]) edge330X6 (combine (rest := [low33X8,low33X9]) edge330X7 (combine (rest := [low33X9]) edge330X8 (combine (rest := []) edge330X9 (nil))))))))))
end EFL13M33Three.QuadNine.NineRows.Track
