module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key320 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 425]
theorem case320 : Sol key320 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(425, [425])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key321 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 4497]
theorem case321 : Sol key321 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(4497, [4497])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key322 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 1432]
theorem case322 : Sol key322 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(1432, [1432])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key323 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 409]
theorem case323 : Sol key323 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(409, [409])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key324 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 908]
theorem case324 : Sol key324 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(908, [908])],[(2,10),(0,10),(1,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key325 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 929]
theorem case325 : Sol key325 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(929, [929])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key326 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 1936]
theorem case326 : Sol key326 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(1936, [1936])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key327 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4104, 4128, 4160, 5120, 116, 5008]
theorem case327 : Sol key327 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(5008, [5008])],[(2,10),(0,10),(1,10),(0,11),(1,11),(3,11),(4,11),(3,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key328 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 143]
theorem case328 : Sol key328 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key329 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 397]
theorem case329 : Sol key329 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(397, [397])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key330 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 5000]
theorem case330 : Sol key330 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5000, [5000])],[(3,11),(0,11),(0,10),(1,10),(2,10),(1,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key331 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 908]
theorem case331 : Sol key331 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(908, [908])],[(2,10),(0,10),(1,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key332 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 3296]
theorem case332 : Sol key332 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(3296, [3296])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key333 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 1480]
theorem case333 : Sol key333 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1480, [1480])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key334 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 199]
theorem case334 : Sol key334 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(199, [199])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key335 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 2276]
theorem case335 : Sol key335 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(2276, [2276])],[(2,10),(0,10),(1,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key336 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 4298]
theorem case336 : Sol key336 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(4298, [4298])],[(1,10),(0,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key337 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 6592]
theorem case337 : Sol key337 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(6592, [6592])],[(0,11),(0,10),(1,10),(2,10),(1,11),(3,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key338 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 453]
theorem case338 : Sol key338 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(453, [453])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key339 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 451]
theorem case339 : Sol key339 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(451, [451])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key340 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 4552]
theorem case340 : Sol key340 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(4552, [4552])],[(3,11),(0,11),(0,10),(1,10),(2,10),(1,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key341 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4128, 5120, 57, 961]
theorem case341 : Sol key341 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(961, [961])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(5,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key342 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4100, 5120, 6144, 4152, 2119]
theorem case342 : Sol key342 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4152, [4152]),(2119, [2119])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key343 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4100, 5120, 6144, 4152, 79]
theorem case343 : Sol key343 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4152, [4152]),(79, [79])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key344 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 4097, 4098, 4100, 5120, 6144, 4152, 2243]
theorem case344 : Sol key344 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4152, [4152]),(2243, [2243])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key345 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4100, 5120, 57, 199]
theorem case345 : Sol key345 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(199, [199])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key346 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4100, 5120, 57, 451]
theorem case346 : Sol key346 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(451, [451])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key347 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4100, 5120, 57, 1480]
theorem case347 : Sol key347 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1480, [1480])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key348 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4097, 4098, 4100, 5120, 57, 961]
theorem case348 : Sol key348 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(961, [961])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key349 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 2246]
theorem case349 : Sol key349 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2246, [2246])],[(1,10),(0,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key350 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 2498]
theorem case350 : Sol key350 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2498, [2498])],[(1,10),(0,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key351 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 199]
theorem case351 : Sol key351 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(199, [199])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key352 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 451]
theorem case352 : Sol key352 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(451, [451])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key353 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 961]
theorem case353 : Sol key353 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(961, [961])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key354 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 419]
theorem case354 : Sol key354 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(419, [419])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key355 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 929]
theorem case355 : Sol key355 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(929, [929])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key356 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 167]
theorem case356 : Sol key356 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(167, [167])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key357 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 2468]
theorem case357 : Sol key357 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(2468, [2468])],[(2,10),(0,10),(1,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key358 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 421]
theorem case358 : Sol key358 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(421, [421])],[(0,10),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key359 : List Nat := [1025, 1026, 1028, 2049, 2050, 2056, 2064, 4100, 4128, 4160, 5120, 120, 7040]
theorem case359 : Sol key359 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(7040, [7040])],[(0,11),(0,10),(1,10),(2,10),(1,11),(3,11),(4,11),(2,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key360 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 143]
theorem case360 : Sol key360 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(143, [143])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key361 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 6532]
theorem case361 : Sol key361 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(6532, [6532])],[(2,10),(0,10),(1,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key362 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 2438]
theorem case362 : Sol key362 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(2438, [2438])],[(1,10),(0,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key363 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 4485]
theorem case363 : Sol key363 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(4485, [4485])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key364 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 391]
theorem case364 : Sol key364 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(391, [391])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key365 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 397]
theorem case365 : Sol key365 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(397, [397])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key366 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 4497]
theorem case366 : Sol key366 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(4497, [4497])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key367 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 403]
theorem case367 : Sol key367 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(403, [403])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key368 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 1936]
theorem case368 : Sol key368 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(1936, [1936])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key369 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 451]
theorem case369 : Sol key369 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(451, [451])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key370 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 961]
theorem case370 : Sol key370 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(961, [961])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key371 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 155]
theorem case371 : Sol key371 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(155, [155])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key372 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 409]
theorem case372 : Sol key372 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(409, [409])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key373 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4104, 4160, 5120, 116, 914]
theorem case373 : Sol key373 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(116, [116]),(914, [914])],[(1,10),(0,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(3,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key374 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4112, 4128, 4160, 5120, 120, 4111]
theorem case374 : Sol key374 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(4111, [4111])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key375 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4112, 4128, 4160, 5120, 120, 4235]
theorem case375 : Sol key375 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(4235, [4235])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key376 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4112, 4128, 4160, 5120, 120, 151]
theorem case376 : Sol key376 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(151, [151])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key377 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4112, 4128, 4160, 5120, 120, 4489]
theorem case377 : Sol key377 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(4489, [4489])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key378 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4112, 4128, 4160, 5120, 120, 403]
theorem case378 : Sol key378 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(403, [403])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key379 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4112, 4128, 4160, 5120, 120, 5000]
theorem case379 : Sol key379 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5000, [5000])],[(3,11),(0,11),(0,10),(1,10),(2,10),(1,11),(2,11),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key380 : List Nat := [1025, 1026, 1028, 2049, 2050, 2052, 2056, 4112, 4128, 4160, 5120, 120, 913]
theorem case380 : Sol key380 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(913, [913])],[(0,10),(1,10),(2,10),(0,11),(1,11),(2,11),(3,11),(4,12),(5,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key381 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 398]
theorem case381 : Sol key381 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(398, [398])],[(1,10),(0,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key382 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 906]
theorem case382 : Sol key382 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(906, [906])],[(1,10),(0,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key383 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 143]
theorem case383 : Sol key383 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key384 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 4489]
theorem case384 : Sol key384 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(4489, [4489])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key385 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 395]
theorem case385 : Sol key385 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(395, [395])],[(0,10),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key386 : List Nat := [1025, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4160, 5120, 120, 5000]
theorem case386 : Sol key386 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(5000, [5000])],[(3,11),(0,11),(0,10),(1,10),(2,10),(4,11),(5,11),(1,12),(2,12),(6,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key387 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 5120, 120, 143]
theorem case387 : Sol key387 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key388 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 5120, 120, 395]
theorem case388 : Sol key388 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(395, [395])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key389 : List Nat := [1025, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 5120, 120, 905]
theorem case389 : Sol key389 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(905, [905])],[(0,10),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key390 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4100, 4104, 4112, 4128, 6144, 57, 199]
theorem case390 : Sol key390 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(199, [199])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key391 : List Nat := [1025, 1026, 2049, 2050, 2052, 4100, 4104, 4112, 4128, 4160, 6144, 120, 397]
theorem case391 : Sol key391 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(397, [397])],[(0,10),(1,10),(0,11),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key392 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 1180]
theorem case392 : Sol key392 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(1180, [1180])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key393 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 158]
theorem case393 : Sol key393 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(158, [158])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key394 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 7552]
theorem case394 : Sol key394 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(7552, [7552])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key395 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 1428]
theorem case395 : Sol key395 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(1428, [1428])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key396 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 412]
theorem case396 : Sol key396 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(412, [412])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key397 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 7040]
theorem case397 : Sol key397 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(7040, [7040])],[(0,10),(1,10),(0,11),(2,11),(3,11),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key398 : List Nat := [1025, 1026, 2049, 2052, 2056, 4098, 4100, 4104, 4112, 4128, 4160, 2160, 916]
theorem case398 : Sol key398 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2160, [2160]),(916, [916])],[(0,10),(1,10),(0,11),(2,11),(3,11),(2,12),(1,12),(3,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key399 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 6144, 27, 3176]
theorem case399 : Sol key399 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(3176, [3176])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key400 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 6144, 27, 1132]
theorem case400 : Sol key400 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(1132, [1132])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key401 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 6144, 27, 5344]
theorem case401 : Sol key401 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(5344, [5344])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key402 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 6144, 27, 2280]
theorem case402 : Sol key402 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(2280, [2280])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key403 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4100, 4104, 4112, 4128, 6144, 57, 3272]
theorem case403 : Sol key403 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(3272, [3272])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key404 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4100, 4104, 4112, 4128, 6144, 57, 1228]
theorem case404 : Sol key404 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(1228, [1228])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key405 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4100, 4104, 4112, 4128, 6144, 57, 5568]
theorem case405 : Sol key405 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(5568, [5568])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key406 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4100, 4104, 4112, 4128, 6144, 57, 453]
theorem case406 : Sol key406 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(453, [453])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key407 : List Nat := [1025, 1026, 2049, 2050, 2052, 4097, 4100, 4104, 4112, 4128, 6144, 57, 2504]
theorem case407 : Sol key407 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(2504, [2504])],[(0,10),(1,10),(0,11),(1,11),(2,11),(0,12),(2,12),(3,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key408 : List Nat := [1025, 1026, 2049, 2050, 2052, 4100, 4104, 4112, 4128, 4160, 6144, 120, 1420]
theorem case408 : Sol key408 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(1420, [1420])],[(0,10),(1,10),(0,11),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(6,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key409 : List Nat := [513, 1025, 1026, 1536, 2049, 2052, 2056, 4097, 4608, 5120, 6144, 526, 2672]
theorem case409 : Sol key409 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(526, [526]),(2672, [2672])],[(0,9),(1,10),(0,10),(9,10),(0,11),(2,11),(3,11),(0,12),(9,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key410 : List Nat := [513, 1025, 1026, 1536, 2049, 2052, 2056, 4097, 4608, 5120, 6144, 526, 115]
theorem case410 : Sol key410 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(526, [526]),(115, [115])],[(0,9),(0,10),(1,10),(9,10),(0,11),(2,11),(3,11),(0,12),(9,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key411 : List Nat := [513, 1025, 1026, 1536, 2049, 2052, 2056, 4097, 4608, 5120, 6144, 526, 1140]
theorem case411 : Sol key411 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(526, [526]),(1140, [1140])],[(1,10),(0,10),(0,9),(9,10),(0,11),(2,11),(3,11),(0,12),(9,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key412 : List Nat := [513, 1025, 1026, 1536, 2049, 2052, 2056, 4097, 4608, 5120, 6144, 526, 117]
theorem case412 : Sol key412 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(526, [526]),(117, [117])],[(0,9),(0,10),(1,10),(9,10),(0,11),(2,11),(3,11),(0,12),(9,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key413 : List Nat := [513, 1025, 1536, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 6144, 2073, 558]
theorem case413 : Sol key413 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2073, [2073]),(558, [558])],[(0,9),(0,10),(9,10),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key414 : List Nat := [513, 1025, 1536, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 6144, 2073, 103]
theorem case414 : Sol key414 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2073, [2073]),(103, [103])],[(0,9),(0,10),(9,10),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key415 : List Nat := [513, 1025, 1536, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 6144, 2073, 618]
theorem case415 : Sol key415 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2073, [2073]),(618, [618])],[(0,9),(0,10),(9,10),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR00320N96 := [key320,key321,key322,key323,key324,key325,key326,key327,key328,key329,key330,key331,key332,key333,key334,key335,key336,key337,key338,key339,key340,key341,key342,key343,key344,key345,key346,key347,key348,key349,key350,key351,key352,key353,key354,key355,key356,key357,key358,key359,key360,key361,key362,key363,key364,key365,key366,key367,key368,key369,key370,key371,key372,key373,key374,key375,key376,key377,key378,key379,key380,key381,key382,key383,key384,key385,key386,key387,key388,key389,key390,key391,key392,key393,key394,key395,key396,key397,key398,key399,key400,key401,key402,key403,key404,key405,key406,key407,key408,key409,key410,key411,key412,key413,key414,key415]
theorem checkedR00320N96 : ∀ k ∈ keysR00320N96, Sol k :=
  cons_solved case320 <| cons_solved case321 <| cons_solved case322 <| cons_solved case323 <| cons_solved case324 <| cons_solved case325 <| cons_solved case326 <| cons_solved case327 <| cons_solved case328 <| cons_solved case329 <| cons_solved case330 <| cons_solved case331 <| cons_solved case332 <| cons_solved case333 <| cons_solved case334 <| cons_solved case335 <| cons_solved case336 <| cons_solved case337 <| cons_solved case338 <| cons_solved case339 <| cons_solved case340 <| cons_solved case341 <| cons_solved case342 <| cons_solved case343 <| cons_solved case344 <| cons_solved case345 <| cons_solved case346 <| cons_solved case347 <| cons_solved case348 <| cons_solved case349 <| cons_solved case350 <| cons_solved case351 <| cons_solved case352 <| cons_solved case353 <| cons_solved case354 <| cons_solved case355 <| cons_solved case356 <| cons_solved case357 <| cons_solved case358 <| cons_solved case359 <| cons_solved case360 <| cons_solved case361 <| cons_solved case362 <| cons_solved case363 <| cons_solved case364 <| cons_solved case365 <| cons_solved case366 <| cons_solved case367 <| cons_solved case368 <| cons_solved case369 <| cons_solved case370 <| cons_solved case371 <| cons_solved case372 <| cons_solved case373 <| cons_solved case374 <| cons_solved case375 <| cons_solved case376 <| cons_solved case377 <| cons_solved case378 <| cons_solved case379 <| cons_solved case380 <| cons_solved case381 <| cons_solved case382 <| cons_solved case383 <| cons_solved case384 <| cons_solved case385 <| cons_solved case386 <| cons_solved case387 <| cons_solved case388 <| cons_solved case389 <| cons_solved case390 <| cons_solved case391 <| cons_solved case392 <| cons_solved case393 <| cons_solved case394 <| cons_solved case395 <| cons_solved case396 <| cons_solved case397 <| cons_solved case398 <| cons_solved case399 <| cons_solved case400 <| cons_solved case401 <| cons_solved case402 <| cons_solved case403 <| cons_solved case404 <| cons_solved case405 <| cons_solved case406 <| cons_solved case407 <| cons_solved case408 <| cons_solved case409 <| cons_solved case410 <| cons_solved case411 <| cons_solved case412 <| cons_solved case413 <| cons_solved case414 <| cons_solved case415 <| by simp
end EFLM30Mixed
