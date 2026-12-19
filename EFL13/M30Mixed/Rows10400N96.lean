module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key10400 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4112, 4224, 777, 1698]
theorem case10400 : Sol key10400 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(777, [777]),(1698, [1698])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10401 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4112, 4128, 928, 107]
theorem case10401 : Sol key10401 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(928, [928]),(107, [107])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10402 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4112, 4224, 777, 1682]
theorem case10402 : Sol key10402 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(777, [777]),(1682, [1682])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10403 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4112, 4224, 777, 5666]
theorem case10403 : Sol key10403 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(777, [777]),(5666, [5666])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10404 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4112, 4224, 777, 1586]
theorem case10404 : Sol key10404 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(777, [777]),(1586, [1586])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10405 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4112, 4608, 808, 3396]
theorem case10405 : Sol key10405 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(808, [808]),(3396, [3396])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10406 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4112, 298, 3396]
theorem case10406 : Sol key10406 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(3396, [3396])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10407 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4112, 4160, 360, 3268]
theorem case10407 : Sol key10407 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(360, [360]),(3268, [3268])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10408 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4112, 4608, 808, 7488]
theorem case10408 : Sol key10408 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(808, [808]),(7488, [7488])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10409 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4224, 4400, 94]
theorem case10409 : Sol key10409 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(94, [94])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10410 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 109]
theorem case10410 : Sol key10410 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(109, [109])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10411 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 333]
theorem case10411 : Sol key10411 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(333, [333])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10412 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 93]
theorem case10412 : Sol key10412 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(93, [93])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10413 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 341]
theorem case10413 : Sol key10413 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(341, [341])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10414 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 285]
theorem case10414 : Sol key10414 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(285, [285])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10415 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 61]
theorem case10415 : Sol key10415 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(61, [61])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10416 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 61]
theorem case10416 : Sol key10416 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(61, [61])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10417 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 117]
theorem case10417 : Sol key10417 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(117, [117])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10418 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4224, 4400, 158]
theorem case10418 : Sol key10418 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4400, [4400]),(158, [158])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10419 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4112, 298, 6976]
theorem case10419 : Sol key10419 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(6976, [6976])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10420 : List Nat := [257, 514, 1028, 1032, 2064, 2080, 4097, 4098, 4100, 4104, 4112, 4896, 468]
theorem case10420 : Sol key10420 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4896, [4896]),(468, [468])],[(0,8),(1,9),(2,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10421 : List Nat := [257, 514, 1028, 1032, 2064, 2080, 4097, 4098, 4100, 4104, 4112, 4896, 460]
theorem case10421 : Sol key10421 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4896, [4896]),(460, [460])],[(0,8),(1,9),(2,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10422 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4112, 4160, 360, 1428]
theorem case10422 : Sol key10422 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(360, [360]),(1428, [1428])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(4,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10423 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 6144, 2316, 880]
theorem case10423 : Sol key10423 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(880, [880])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10424 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 6144, 2316, 976]
theorem case10424 : Sol key10424 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(976, [976])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10425 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 4160, 332, 944]
theorem case10425 : Sol key10425 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(332, [332]),(944, [944])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10426 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4112, 4608, 808, 1476]
theorem case10426 : Sol key10426 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(808, [808]),(1476, [1476])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10427 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4112, 4608, 808, 1364]
theorem case10427 : Sol key10427 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(808, [808]),(1364, [1364])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10428 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4112, 4224, 777, 690]
theorem case10428 : Sol key10428 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(777, [777]),(690, [690])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10429 : List Nat := [129, 258, 516, 1032, 2049, 2064, 4098, 4100, 4104, 4112, 4352, 5760, 626]
theorem case10429 : Sol key10429 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5760, [5760]),(626, [626])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(1,12),(2,12),(3,12),(4,12),(8,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10430 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4112, 4128, 928, 601]
theorem case10430 : Sol key10430 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(928, [928]),(601, [601])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10431 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 2063]
theorem case10431 : Sol key10431 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(2063, [2063])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10432 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4104, 4112, 4128, 4166, 7936]
theorem case10432 : Sol key10432 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4166, [4166]),(7936, [7936])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10433 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4104, 4112, 4128, 4166, 1888]
theorem case10433 : Sol key10433 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4166, [4166]),(1888, [1888])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10434 : List Nat := [257, 514, 1028, 1032, 2052, 2064, 2080, 4097, 4098, 4112, 4128, 2824, 1392]
theorem case10434 : Sol key10434 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2824, [2824]),(1392, [1392])],[(0,8),(1,9),(2,10),(3,10),(2,11),(4,11),(5,11),(0,12),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10435 : List Nat := [257, 514, 1028, 1032, 2052, 2064, 2080, 4097, 4098, 4112, 4128, 2824, 496]
theorem case10435 : Sol key10435 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2824, [2824]),(496, [496])],[(0,8),(1,9),(2,10),(3,10),(2,11),(4,11),(5,11),(0,12),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10436 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 6144, 2316, 1585]
theorem case10436 : Sol key10436 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(1585, [1585])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10437 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 6144, 2316, 1840]
theorem case10437 : Sol key10437 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(1840, [1840])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10438 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 6144, 2316, 5952]
theorem case10438 : Sol key10438 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(5952, [5952])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10439 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 6144, 2316, 1872]
theorem case10439 : Sol key10439 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(1872, [1872])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10440 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 6144, 2316, 3776]
theorem case10440 : Sol key10440 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(3776, [3776])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10441 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 6144, 2316, 496]
theorem case10441 : Sol key10441 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2316, [2316]),(496, [496])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10442 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 4160, 332, 1840]
theorem case10442 : Sol key10442 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(332, [332]),(1840, [1840])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10443 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 4160, 332, 1648]
theorem case10443 : Sol key10443 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(332, [332]),(1648, [1648])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10444 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4112, 4224, 777, 1760]
theorem case10444 : Sol key10444 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(777, [777]),(1760, [1760])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10445 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4112, 4128, 928, 539]
theorem case10445 : Sol key10445 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(928, [928]),(539, [539])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10446 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4112, 4128, 928, 59]
theorem case10446 : Sol key10446 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(928, [928]),(59, [59])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10447 : List Nat := [129, 258, 516, 1032, 2049, 2064, 4098, 4100, 4104, 4112, 4224, 5888, 158]
theorem case10447 : Sol key10447 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5888, [5888]),(158, [158])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(1,12),(2,12),(3,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10448 : List Nat := [129, 258, 516, 1032, 2049, 2064, 4098, 4100, 4104, 4112, 4224, 5888, 496]
theorem case10448 : Sol key10448 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5888, [5888]),(496, [496])],[(0,7),(1,8),(2,9),(3,10),(0,11),(4,11),(1,12),(2,12),(3,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10449 : List Nat := [129, 258, 516, 1032, 2049, 2050, 2064, 4100, 4104, 4112, 4224, 3840, 752]
theorem case10449 : Sol key10449 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(3840, [3840]),(752, [752])],[(0,7),(1,8),(2,9),(3,10),(0,11),(1,11),(4,11),(2,12),(3,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10450 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4112, 4224, 777, 1712]
theorem case10450 : Sol key10450 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(777, [777]),(1712, [1712])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10451 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4112, 4128, 270, 1840]
theorem case10451 : Sol key10451 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(270, [270]),(1840, [1840])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10452 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4112, 4128, 270, 5952]
theorem case10452 : Sol key10452 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(270, [270]),(5952, [5952])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10453 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4112, 4128, 270, 1872]
theorem case10453 : Sol key10453 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(270, [270]),(1872, [1872])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10454 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4112, 4128, 270, 880]
theorem case10454 : Sol key10454 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(270, [270]),(880, [880])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10455 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4112, 4128, 270, 242]
theorem case10455 : Sol key10455 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(270, [270]),(242, [242])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10456 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 4160, 332, 7936]
theorem case10456 : Sol key10456 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(332, [332]),(7936, [7936])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10457 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 4160, 332, 3776]
theorem case10457 : Sol key10457 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(332, [332]),(3776, [3776])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10458 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4112, 4128, 4160, 332, 1744]
theorem case10458 : Sol key10458 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(332, [332]),(1744, [1744])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(4,12),(5,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10459 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4104, 4224, 785, 738]
theorem case10459 : Sol key10459 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(785, [785]),(738, [738])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10460 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4097, 4100, 4104, 4224, 785, 682]
theorem case10460 : Sol key10460 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(785, [785]),(682, [682])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(0,12),(2,12),(3,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10461 : List Nat := [129, 258, 516, 1025, 1032, 2050, 2064, 4100, 4104, 4128, 4224, 816, 714]
theorem case10461 : Sol key10461 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(816, [816]),(714, [714])],[(0,7),(1,8),(2,9),(0,10),(3,10),(1,11),(4,11),(2,12),(3,12),(5,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10462 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4112, 298, 1364]
theorem case10462 : Sol key10462 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(1364, [1364])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10463 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4104, 4112, 4128, 4166, 872]
theorem case10463 : Sol key10463 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4166, [4166]),(872, [872])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10464 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4112, 4608, 808, 1744]
theorem case10464 : Sol key10464 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(808, [808]),(1744, [1744])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10465 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4112, 298, 1488]
theorem case10465 : Sol key10465 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298, [298]),(1488, [1488])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10466 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4104, 4112, 4128, 4166, 856]
theorem case10466 : Sol key10466 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4166, [4166]),(856, [856])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10467 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4104, 4112, 4128, 4166, 7040]
theorem case10467 : Sol key10467 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4166, [4166]),(7040, [7040])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10468 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 47]
theorem case10468 : Sol key10468 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(47, [47])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10469 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4104, 4112, 4128, 4166, 968]
theorem case10469 : Sol key10469 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4166, [4166]),(968, [968])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10470 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4104, 4112, 4128, 4166, 992]
theorem case10470 : Sol key10470 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4166, [4166]),(992, [992])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10471 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 6211]
theorem case10471 : Sol key10471 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(6211, [6211])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10472 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 115]
theorem case10472 : Sol key10472 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(115, [115])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10473 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 182]
theorem case10473 : Sol key10473 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(182, [182])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10474 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 242]
theorem case10474 : Sol key10474 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(242, [242])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10475 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 214]
theorem case10475 : Sol key10475 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(214, [214])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10476 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4224, 4392, 230]
theorem case10476 : Sol key10476 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(230, [230])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10477 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4224, 4392, 182]
theorem case10477 : Sol key10477 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(182, [182])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10478 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4224, 4392, 118]
theorem case10478 : Sol key10478 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(118, [118])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10479 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4112, 4608, 808, 2500]
theorem case10479 : Sol key10479 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(808, [808]),(2500, [2500])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10480 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4104, 4112, 4512, 3333]
theorem case10480 : Sol key10480 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4512, [4512]),(3333, [3333])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(3,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10481 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4112, 4608, 808, 468]
theorem case10481 : Sol key10481 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(808, [808]),(468, [468])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10482 : List Nat := [257, 258, 513, 516, 1032, 1040, 2080, 2112, 4098, 4104, 4128, 4180, 2712]
theorem case10482 : Sol key10482 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4180, [4180]),(2712, [2712])],[(0,8),(1,8),(0,9),(2,9),(3,10),(4,10),(5,11),(6,11),(1,12),(3,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10483 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4104, 4160, 368, 2318]
theorem case10483 : Sol key10483 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(368, [368]),(2318, [2318])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10484 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4104, 4160, 368, 2126]
theorem case10484 : Sol key10484 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(368, [368]),(2126, [2126])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10485 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4104, 4160, 368, 2444]
theorem case10485 : Sol key10485 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(368, [368]),(2444, [2444])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(3,12),(6,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10486 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4104, 4608, 816, 2380]
theorem case10486 : Sol key10486 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(816, [816]),(2380, [2380])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10487 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4104, 4608, 816, 460]
theorem case10487 : Sol key10487 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(816, [816]),(460, [460])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10488 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4100, 4104, 4608, 816, 2760]
theorem case10488 : Sol key10488 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(816, [816]),(2760, [2760])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(2,12),(3,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10489 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4104, 306, 2063]
theorem case10489 : Sol key10489 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(306, [306]),(2063, [2063])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10490 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4104, 306, 2126]
theorem case10490 : Sol key10490 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(306, [306]),(2126, [2126])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10491 : List Nat := [257, 514, 516, 1026, 1032, 2064, 2080, 4097, 4098, 4100, 4104, 306, 2246]
theorem case10491 : Sol key10491 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(306, [306]),(2246, [2246])],[(0,8),(1,9),(2,9),(1,10),(3,10),(4,11),(5,11),(0,12),(1,12),(2,12),(3,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10492 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 62]
theorem case10492 : Sol key10492 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(62, [62])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10493 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 122]
theorem case10493 : Sol key10493 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(122, [122])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10494 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4128, 4488, 94]
theorem case10494 : Sol key10494 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4488, [4488]),(94, [94])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key10495 : List Nat := [129, 258, 513, 516, 1026, 1032, 2064, 2080, 4100, 4112, 4224, 4392, 206]
theorem case10495 : Sol key10495 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(4392, [4392]),(206, [206])],[(0,7),(1,8),(0,9),(2,9),(1,10),(3,10),(4,11),(5,11),(2,12),(4,12),(7,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR10400N96 := [key10400,key10401,key10402,key10403,key10404,key10405,key10406,key10407,key10408,key10409,key10410,key10411,key10412,key10413,key10414,key10415,key10416,key10417,key10418,key10419,key10420,key10421,key10422,key10423,key10424,key10425,key10426,key10427,key10428,key10429,key10430,key10431,key10432,key10433,key10434,key10435,key10436,key10437,key10438,key10439,key10440,key10441,key10442,key10443,key10444,key10445,key10446,key10447,key10448,key10449,key10450,key10451,key10452,key10453,key10454,key10455,key10456,key10457,key10458,key10459,key10460,key10461,key10462,key10463,key10464,key10465,key10466,key10467,key10468,key10469,key10470,key10471,key10472,key10473,key10474,key10475,key10476,key10477,key10478,key10479,key10480,key10481,key10482,key10483,key10484,key10485,key10486,key10487,key10488,key10489,key10490,key10491,key10492,key10493,key10494,key10495]
theorem checkedR10400N96 : ∀ k ∈ keysR10400N96, Sol k :=
  cons_solved case10400 <| cons_solved case10401 <| cons_solved case10402 <| cons_solved case10403 <| cons_solved case10404 <| cons_solved case10405 <| cons_solved case10406 <| cons_solved case10407 <| cons_solved case10408 <| cons_solved case10409 <| cons_solved case10410 <| cons_solved case10411 <| cons_solved case10412 <| cons_solved case10413 <| cons_solved case10414 <| cons_solved case10415 <| cons_solved case10416 <| cons_solved case10417 <| cons_solved case10418 <| cons_solved case10419 <| cons_solved case10420 <| cons_solved case10421 <| cons_solved case10422 <| cons_solved case10423 <| cons_solved case10424 <| cons_solved case10425 <| cons_solved case10426 <| cons_solved case10427 <| cons_solved case10428 <| cons_solved case10429 <| cons_solved case10430 <| cons_solved case10431 <| cons_solved case10432 <| cons_solved case10433 <| cons_solved case10434 <| cons_solved case10435 <| cons_solved case10436 <| cons_solved case10437 <| cons_solved case10438 <| cons_solved case10439 <| cons_solved case10440 <| cons_solved case10441 <| cons_solved case10442 <| cons_solved case10443 <| cons_solved case10444 <| cons_solved case10445 <| cons_solved case10446 <| cons_solved case10447 <| cons_solved case10448 <| cons_solved case10449 <| cons_solved case10450 <| cons_solved case10451 <| cons_solved case10452 <| cons_solved case10453 <| cons_solved case10454 <| cons_solved case10455 <| cons_solved case10456 <| cons_solved case10457 <| cons_solved case10458 <| cons_solved case10459 <| cons_solved case10460 <| cons_solved case10461 <| cons_solved case10462 <| cons_solved case10463 <| cons_solved case10464 <| cons_solved case10465 <| cons_solved case10466 <| cons_solved case10467 <| cons_solved case10468 <| cons_solved case10469 <| cons_solved case10470 <| cons_solved case10471 <| cons_solved case10472 <| cons_solved case10473 <| cons_solved case10474 <| cons_solved case10475 <| cons_solved case10476 <| cons_solved case10477 <| cons_solved case10478 <| cons_solved case10479 <| cons_solved case10480 <| cons_solved case10481 <| cons_solved case10482 <| cons_solved case10483 <| cons_solved case10484 <| cons_solved case10485 <| cons_solved case10486 <| cons_solved case10487 <| cons_solved case10488 <| cons_solved case10489 <| cons_solved case10490 <| cons_solved case10491 <| cons_solved case10492 <| cons_solved case10493 <| cons_solved case10494 <| cons_solved case10495 <| by simp
end EFLM30Mixed
