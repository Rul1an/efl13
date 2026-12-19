module
public import EFL13.Quick.PlanQuick
public import EFL13.M30Mixed.Plan
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key512 : List Nat := [513, 1026, 1028, 1032, 2049, 2050, 2064, 4128, 4608, 5120, 6144, 60, 4548]
theorem case512 : Sol key512 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(4548, [4548])],[(0,9),(2,10),(1,10),(3,10),(0,11),(1,11),(4,11),(5,12),(9,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key513 : List Nat := [513, 1026, 1028, 1032, 2049, 2050, 2064, 4128, 4608, 5120, 6144, 60, 1488]
theorem case513 : Sol key513 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(1488, [1488])],[(0,9),(1,10),(2,10),(3,10),(0,11),(1,11),(4,11),(5,12),(9,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key514 : List Nat := [513, 1026, 1028, 1032, 2049, 2050, 2064, 4128, 4608, 5120, 6144, 60, 4560]
theorem case514 : Sol key514 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60, [60]),(4560, [4560])],[(0,9),(2,10),(1,10),(3,10),(0,11),(1,11),(4,11),(5,12),(9,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key515 : List Nat := [513, 1025, 1026, 2050, 2052, 4097, 4100, 4104, 4112, 4608, 6144, 2073, 620]
theorem case515 : Sol key515 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(2073, [2073]),(620, [620])],[(0,9),(0,10),(1,10),(1,11),(2,11),(0,12),(2,12),(3,12),(4,12),(9,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key516 : List Nat := [513, 1025, 1026, 2050, 2052, 4097, 4100, 4104, 4112, 4128, 4608, 57, 199]
theorem case516 : Sol key516 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(199, [199])],[(0,9),(0,10),(1,10),(1,11),(2,11),(0,12),(2,12),(3,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key517 : List Nat := [513, 1025, 1026, 2050, 2052, 4097, 4100, 4104, 4112, 4128, 4608, 57, 716]
theorem case517 : Sol key517 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(716, [716])],[(0,9),(0,10),(1,10),(1,11),(2,11),(0,12),(2,12),(3,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key518 : List Nat := [513, 1025, 1026, 2050, 2052, 4100, 4104, 4112, 4128, 4160, 4608, 120, 398]
theorem case518 : Sol key518 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(398, [398])],[(0,9),(0,10),(1,10),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(6,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key519 : List Nat := [513, 1025, 1026, 2050, 2052, 4100, 4104, 4112, 4128, 4160, 4608, 120, 908]
theorem case519 : Sol key519 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(908, [908])],[(0,9),(0,10),(1,10),(1,11),(2,11),(2,12),(3,12),(4,12),(5,12),(6,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key520 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 1580]
theorem case520 : Sol key520 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(1580, [1580])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key521 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 3632]
theorem case521 : Sol key521 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(3632, [3632])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key522 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 1588]
theorem case522 : Sol key522 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(1588, [1588])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key523 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 7264]
theorem case523 : Sol key523 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(7264, [7264])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key524 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 614]
theorem case524 : Sol key524 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(614, [614])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key525 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 5224]
theorem case525 : Sol key525 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(5224, [5224])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key526 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 1132]
theorem case526 : Sol key526 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(1132, [1132])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key527 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 1640]
theorem case527 : Sol key527 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(1640, [1640])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key528 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 3184]
theorem case528 : Sol key528 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(3184, [3184])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key529 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 1140]
theorem case529 : Sol key529 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(1140, [1140])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key530 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 2672]
theorem case530 : Sol key530 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(2672, [2672])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key531 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 4321]
theorem case531 : Sol key531 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(4321, [4321])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key532 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 738]
theorem case532 : Sol key532 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(738, [738])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key533 : List Nat := [513, 1025, 1026, 2049, 2050, 2052, 2056, 4098, 4100, 4112, 4608, 27, 2288]
theorem case533 : Sol key533 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(27, [27]),(2288, [2288])],[(0,9),(0,10),(1,10),(0,11),(1,11),(2,11),(3,11),(1,12),(2,12),(4,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key534 : List Nat := [513, 1025, 1026, 1536, 2049, 2052, 2560, 4097, 4104, 5120, 6144, 526, 4720]
theorem case534 : Sol key534 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(526, [526]),(4720, [4720])],[(0,9),(1,10),(0,10),(9,10),(0,11),(2,11),(9,11),(0,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key535 : List Nat := [513, 1025, 1026, 1536, 2049, 2052, 2560, 4097, 4104, 5120, 6144, 526, 121]
theorem case535 : Sol key535 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(526, [526]),(121, [121])],[(0,9),(0,10),(1,10),(9,10),(0,11),(2,11),(9,11),(0,12),(3,12),(10,12),(11,12)]⟩ (Plan.of_quick (by decide +kernel))

def key536 : List Nat := [513, 1025, 1536, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 57, 590]
theorem case536 : Sol key536 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(590, [590])],[(0,9),(0,10),(9,10),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key537 : List Nat := [513, 1025, 1536, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 57, 199]
theorem case537 : Sol key537 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(199, [199])],[(0,9),(0,10),(9,10),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key538 : List Nat := [513, 1025, 1536, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 57, 714]
theorem case538 : Sol key538 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(714, [714])],[(0,9),(0,10),(9,10),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key539 : List Nat := [513, 1025, 1536, 2050, 2052, 4097, 4098, 4100, 4104, 4112, 4128, 57, 5056]
theorem case539 : Sol key539 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57, [57]),(5056, [5056])],[(0,9),(0,10),(9,10),(1,11),(2,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12)]⟩ (Plan.of_quick (by decide +kernel))

def key540 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 558]
theorem case540 : Sol key540 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(558, [558])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key541 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 3680]
theorem case541 : Sol key541 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(3680, [3680])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key542 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 103]
theorem case542 : Sol key542 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(103, [103])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key543 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 620]
theorem case543 : Sol key543 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(620, [620])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key544 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 4202]
theorem case544 : Sol key544 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(4202, [4202])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key545 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 618]
theorem case545 : Sol key545 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(618, [618])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key546 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 3296]
theorem case546 : Sol key546 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(3296, [3296])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key547 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 229]
theorem case547 : Sol key547 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(229, [229])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key548 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 227]
theorem case548 : Sol key548 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(227, [227])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key549 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 2064, 4097, 4100, 4608, 5120, 1049, 4328]
theorem case549 : Sol key549 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(4328, [4328])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(4,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key550 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4608, 5120, 1080, 79]
theorem case550 : Sol key550 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(79, [79])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key551 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4608, 5120, 1080, 3265]
theorem case551 : Sol key551 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(3265, [3265])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key552 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4608, 5120, 1080, 205]
theorem case552 : Sol key552 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(205, [205])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key553 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4608, 5120, 1080, 4298]
theorem case553 : Sol key553 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4298, [4298])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key554 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4608, 5120, 1080, 203]
theorem case554 : Sol key554 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(203, [203])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key555 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4608, 5120, 1080, 206]
theorem case555 : Sol key555 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(206, [206])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key556 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4608, 5120, 1080, 3520]
theorem case556 : Sol key556 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(3520, [3520])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key557 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4608, 5120, 1080, 4552]
theorem case557 : Sol key557 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4552, [4552])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key558 : List Nat := [513, 1026, 1028, 2050, 2056, 2064, 2080, 4097, 4100, 4608, 5120, 1080, 460]
theorem case558 : Sol key558 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(460, [460])],[(0,9),(1,10),(2,10),(1,11),(3,11),(4,11),(5,11),(0,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key559 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 590]
theorem case559 : Sol key559 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(590, [590])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key560 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 79]
theorem case560 : Sol key560 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(79, [79])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key561 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 3776]
theorem case561 : Sol key561 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(3776, [3776])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key562 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 2246]
theorem case562 : Sol key562 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(2246, [2246])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key563 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 4297]
theorem case563 : Sol key563 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4297, [4297])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key564 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 714]
theorem case564 : Sol key564 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(714, [714])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key565 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 203]
theorem case565 : Sol key565 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(203, [203])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key566 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 206]
theorem case566 : Sol key566 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(206, [206])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key567 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 3520]
theorem case567 : Sol key567 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(3520, [3520])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key568 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 1473]
theorem case568 : Sol key568 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(1473, [1473])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key569 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 4552]
theorem case569 : Sol key569 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4552, [4552])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key570 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 2080, 4098, 4100, 4608, 5120, 1080, 458]
theorem case570 : Sol key570 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(458, [458])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(5,11),(1,12),(2,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key571 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 3072, 4097, 4098, 4100, 4608, 1049, 2598]
theorem case571 : Sol key571 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(2598, [2598])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(10,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key572 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 3072, 4097, 4098, 4100, 4608, 1049, 558]
theorem case572 : Sol key572 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(558, [558])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(10,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key573 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 3072, 4097, 4098, 4100, 4608, 1049, 103]
theorem case573 : Sol key573 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(103, [103])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(10,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key574 : List Nat := [513, 1026, 1028, 2049, 2056, 2064, 3072, 4097, 4098, 4100, 4608, 1049, 227]
theorem case574 : Sol key574 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(227, [227])],[(0,9),(1,10),(2,10),(0,11),(3,11),(4,11),(10,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key575 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4608, 120, 143]
theorem case575 : Sol key575 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(143, [143])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key576 : List Nat := [513, 1026, 1028, 2056, 2064, 2080, 2112, 4097, 4098, 4100, 4608, 120, 398]
theorem case576 : Sol key576 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(120, [120]),(398, [398])],[(0,9),(1,10),(2,10),(3,11),(4,11),(5,11),(6,11),(0,12),(1,12),(2,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key577 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 558]
theorem case577 : Sol key577 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(558, [558])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key578 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 2102]
theorem case578 : Sol key578 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(2102, [2102])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key579 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 566]
theorem case579 : Sol key579 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(566, [566])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key580 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 5728]
theorem case580 : Sol key580 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(5728, [5728])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key581 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 103]
theorem case581 : Sol key581 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(103, [103])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key582 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 618]
theorem case582 : Sol key582 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(618, [618])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key583 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 2162]
theorem case583 : Sol key583 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(2162, [2162])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key584 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 626]
theorem case584 : Sol key584 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(626, [626])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key585 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 5344]
theorem case585 : Sol key585 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(5344, [5344])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key586 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 227]
theorem case586 : Sol key586 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(227, [227])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key587 : List Nat := [513, 1026, 1028, 2049, 2056, 2560, 3072, 4097, 4098, 4100, 4112, 1049, 2288]
theorem case587 : Sol key587 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1049, [1049]),(2288, [2288])],[(0,9),(1,10),(2,10),(0,11),(3,11),(9,11),(10,11),(0,12),(1,12),(2,12),(4,12)]⟩ (Plan.of_quick (by decide +kernel))

def key588 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 103]
theorem case588 : Sol key588 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(103, [103])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key589 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 4174]
theorem case589 : Sol key589 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4174, [4174])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key590 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 79]
theorem case590 : Sol key590 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(79, [79])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key591 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 3265]
theorem case591 : Sol key591 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(3265, [3265])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key592 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 227]
theorem case592 : Sol key592 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(227, [227])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key593 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 230]
theorem case593 : Sol key593 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(230, [230])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key594 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 4298]
theorem case594 : Sol key594 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4298, [4298])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key595 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 203]
theorem case595 : Sol key595 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(203, [203])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key596 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 3520]
theorem case596 : Sol key596 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(3520, [3520])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key597 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 482]
theorem case597 : Sol key597 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(482, [482])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key598 : List Nat := [513, 1026, 1028, 2050, 2052, 2056, 2064, 4097, 4128, 4608, 5120, 1080, 4552]
theorem case598 : Sol key598 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4552, [4552])],[(0,9),(1,10),(2,10),(1,11),(2,11),(3,11),(4,11),(0,12),(5,12),(9,12),(10,12)]⟩ (Plan.of_quick (by decide +kernel))

def key599 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 3072, 4100, 4112, 4128, 4608, 1080, 4171]
theorem case599 : Sol key599 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4171, [4171])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(10,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key600 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 3072, 4100, 4112, 4128, 4608, 1080, 79]
theorem case600 : Sol key600 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(79, [79])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(10,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key601 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 3072, 4100, 4112, 4128, 4608, 1080, 590]
theorem case601 : Sol key601 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(590, [590])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(10,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key602 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 3072, 4100, 4112, 4128, 4608, 1080, 2644]
theorem case602 : Sol key602 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(2644, [2644])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(10,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key603 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 3072, 4100, 4112, 4128, 4608, 1080, 87]
theorem case603 : Sol key603 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(87, [87])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(10,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key604 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 3072, 4100, 4112, 4128, 4608, 1080, 598]
theorem case604 : Sol key604 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(598, [598])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(10,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key605 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 3072, 4100, 4112, 4128, 4608, 1080, 5313]
theorem case605 : Sol key605 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(5313, [5313])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(10,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key606 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 3072, 4100, 4112, 4128, 4608, 1080, 4298]
theorem case606 : Sol key606 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(4298, [4298])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(10,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))

def key607 : List Nat := [513, 1026, 1028, 2049, 2050, 2056, 3072, 4100, 4112, 4128, 4608, 1080, 714]
theorem case607 : Sol key607 := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1080, [1080]),(714, [714])],[(0,9),(1,10),(2,10),(0,11),(1,11),(3,11),(10,11),(2,12),(4,12),(5,12),(9,12)]⟩ (Plan.of_quick (by decide +kernel))
def keysR00512N96 := [key512,key513,key514,key515,key516,key517,key518,key519,key520,key521,key522,key523,key524,key525,key526,key527,key528,key529,key530,key531,key532,key533,key534,key535,key536,key537,key538,key539,key540,key541,key542,key543,key544,key545,key546,key547,key548,key549,key550,key551,key552,key553,key554,key555,key556,key557,key558,key559,key560,key561,key562,key563,key564,key565,key566,key567,key568,key569,key570,key571,key572,key573,key574,key575,key576,key577,key578,key579,key580,key581,key582,key583,key584,key585,key586,key587,key588,key589,key590,key591,key592,key593,key594,key595,key596,key597,key598,key599,key600,key601,key602,key603,key604,key605,key606,key607]
theorem checkedR00512N96 : ∀ k ∈ keysR00512N96, Sol k :=
  cons_solved case512 <| cons_solved case513 <| cons_solved case514 <| cons_solved case515 <| cons_solved case516 <| cons_solved case517 <| cons_solved case518 <| cons_solved case519 <| cons_solved case520 <| cons_solved case521 <| cons_solved case522 <| cons_solved case523 <| cons_solved case524 <| cons_solved case525 <| cons_solved case526 <| cons_solved case527 <| cons_solved case528 <| cons_solved case529 <| cons_solved case530 <| cons_solved case531 <| cons_solved case532 <| cons_solved case533 <| cons_solved case534 <| cons_solved case535 <| cons_solved case536 <| cons_solved case537 <| cons_solved case538 <| cons_solved case539 <| cons_solved case540 <| cons_solved case541 <| cons_solved case542 <| cons_solved case543 <| cons_solved case544 <| cons_solved case545 <| cons_solved case546 <| cons_solved case547 <| cons_solved case548 <| cons_solved case549 <| cons_solved case550 <| cons_solved case551 <| cons_solved case552 <| cons_solved case553 <| cons_solved case554 <| cons_solved case555 <| cons_solved case556 <| cons_solved case557 <| cons_solved case558 <| cons_solved case559 <| cons_solved case560 <| cons_solved case561 <| cons_solved case562 <| cons_solved case563 <| cons_solved case564 <| cons_solved case565 <| cons_solved case566 <| cons_solved case567 <| cons_solved case568 <| cons_solved case569 <| cons_solved case570 <| cons_solved case571 <| cons_solved case572 <| cons_solved case573 <| cons_solved case574 <| cons_solved case575 <| cons_solved case576 <| cons_solved case577 <| cons_solved case578 <| cons_solved case579 <| cons_solved case580 <| cons_solved case581 <| cons_solved case582 <| cons_solved case583 <| cons_solved case584 <| cons_solved case585 <| cons_solved case586 <| cons_solved case587 <| cons_solved case588 <| cons_solved case589 <| cons_solved case590 <| cons_solved case591 <| cons_solved case592 <| cons_solved case593 <| cons_solved case594 <| cons_solved case595 <| cons_solved case596 <| cons_solved case597 <| cons_solved case598 <| cons_solved case599 <| cons_solved case600 <| cons_solved case601 <| cons_solved case602 <| cons_solved case603 <| cons_solved case604 <| cons_solved case605 <| cons_solved case606 <| cons_solved case607 <| by simp
end EFLM30Mixed
