module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0004
public import EFL13.M33Three.PairProof16.Part0006
public import EFL13.M33Three.PairProof16.Part0007
public import EFL13.M33Three.Words16.Part0004
public import EFL13.M33Three.Words16.Part0005
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms512 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2114]
theorem n512 : Done ms512 := by
  apply Done.branch 8 10 [1280, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n510
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n511
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n511
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n511
def ms513 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030]
theorem n513 : Done ms513 := by
  apply Done.branch 1 11 [2050, 2058, 2066, 2082, 2114, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n487
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n504
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n504
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n504
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n512
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n512
def ms514 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2304, 129, 768]
theorem n514 : Done ms514 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok514
def ms515 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2304, 129, 772]
theorem n515 : Done ms515 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok515
def ms516 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2304, 129]
theorem n516 : Done ms516 := by
  apply Done.branch 8 9 [768, 772, 776, 784, 800] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n514
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n515
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n515
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n515
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n515
def ms517 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2304, 133]
theorem n517 : Done ms517 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok517
def ms518 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2304, 1153]
theorem n518 : Done ms518 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok518
def ms519 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2304]
theorem n519 : Done ms519 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 1153] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n516
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n517
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n517
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n517
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n517
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n518
def ms520 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2306, 129]
theorem n520 : Done ms520 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok520
def ms521 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2306, 133]
theorem n521 : Done ms521 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok521
def ms522 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2306, 1153]
theorem n522 : Done ms522 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok522
def ms523 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2306]
theorem n523 : Done ms523 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 1153] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n520
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n521
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n521
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n521
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n521
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n522
def ms524 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049, 2308]
theorem n524 : Done ms524 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok524
def ms525 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2049]
theorem n525 : Done ms525 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n519
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n523
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n524
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n524
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n524
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n524
def ms526 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2053, 2304]
theorem n526 : Done ms526 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok526
def ms527 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2053, 2306]
theorem n527 : Done ms527 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok527
def ms528 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2053, 2312]
theorem n528 : Done ms528 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok528
def ms529 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2053]
theorem n529 : Done ms529 := by
  apply Done.branch 8 11 [2304, 2306, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n526
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n527
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n528
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n528
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n528
def ms530 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2177, 768]
theorem n530 : Done ms530 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok530
def ms531 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2177, 772]
theorem n531 : Done ms531 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok531
def ms532 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090, 2177]
theorem n532 : Done ms532 := by
  apply Done.branch 8 9 [768, 772, 776, 784, 800] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n530
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n531
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n531
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n531
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n531
def ms533 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1090]
theorem n533 : Done ms533 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n525
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n529
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n529
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n529
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n529
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n532
def ms534 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257]
theorem n534 : Done ms534 := by
  apply Done.branch 1 10 [1026, 1030, 1034, 1042, 1058, 1090, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n497
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n513
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n513
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n513
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n513
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n533
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n533
def ms535 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282, 2049, 2112, 513]
theorem n535 : Done ms535 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok535
def ms536 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282, 2049, 2112, 521]
theorem n536 : Done ms536 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok536
def ms537 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282, 2049, 2112]
theorem n537 : Done ms537 := by
  apply Done.branch 0 9 [513, 521, 529, 545] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n535
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n536
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n536
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n536
def ms538 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282, 2049, 2114]
theorem n538 : Done ms538 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok538
def ms539 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282, 2049, 2116]
theorem n539 : Done ms539 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok539
def ms540 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282, 2049, 2120]
theorem n540 : Done ms540 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok540
def ms541 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282, 2049]
theorem n541 : Done ms541 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n537
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n538
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n539
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n540
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n540
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n540
def ms542 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282, 2057]
theorem n542 : Done ms542 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok542
def ms543 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282, 2177]
theorem n543 : Done ms543 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok543
def ms544 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261, 1282]
theorem n544 : Done ms544 := by
  apply Done.branch 0 11 [2049, 2057, 2065, 2081, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n541
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n542
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n542
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n542
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n543
def ms545 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 261]
theorem n545 : Done ms545 := by
  apply Done.branch 1 8 [258, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n305
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n414
  · exact Done.rename 0xcba9786524310 (by decide +kernel) n414
  · exact Done.rename 0xcba9786254310 (by decide +kernel) n414
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n544
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n544
def ms546 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 66, 1153, 2050]
theorem n546 : Done ms546 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok546
def ms547 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 66, 1153, 2054]
theorem n547 : Done ms547 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok547
def ms548 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 66, 1153, 2306]
theorem n548 : Done ms548 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok548
def ms549 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 66, 1153]
theorem n549 : Done ms549 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n546
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n547
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n547
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n547
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n547
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n548
def ms550 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 66]
theorem n550 : Done ms550 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n307
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n418
  · exact Done.rename 0xcba9876542301 (by decide +kernel) n418
  · exact Done.rename 0xcba9876524301 (by decide +kernel) n418
  · exact Done.rename 0xcba9876254301 (by decide +kernel) n418
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n549
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n549
def ms551 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 70, 1282]
theorem n551 : Done ms551 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok551
def ms552 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 70]
theorem n552 : Done ms552 := by
  apply Done.branch 1 8 [258, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n309
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n422
  · exact Done.rename 0xcba9786524310 (by decide +kernel) n422
  · exact Done.rename 0xcba9786254310 (by decide +kernel) n422
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n551
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n551
def ms553 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 1090, 2049, 2176]
theorem n553 : Done ms553 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok553
def ms554 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 1090, 2049, 2180]
theorem n554 : Done ms554 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok554
def ms555 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 1090, 2049]
theorem n555 : Done ms555 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n553
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n554
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n554
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n554
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n554
def ms556 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 1090, 2053]
theorem n556 : Done ms556 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok556
def ms557 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 1090, 2177]
theorem n557 : Done ms557 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok557
def ms558 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769, 1090]
theorem n558 : Done ms558 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n555
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n556
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n556
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n556
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n556
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n557
def ms559 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 769]
theorem n559 : Done ms559 := by
  apply Done.branch 1 6 [66, 70, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n550
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n552
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n552
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n552
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n552
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n558
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n558
def ms560 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2050, 66, 129, 768]
theorem n560 : Done ms560 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok560
def ms561 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2050, 66, 129, 772]
theorem n561 : Done ms561 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok561
def ms562 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2050, 66, 129]
theorem n562 : Done ms562 := by
  apply Done.branch 8 9 [768, 772, 776, 784, 800] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n560
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n561
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n561
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n561
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n561
def ms563 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2050, 66, 133]
theorem n563 : Done ms563 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok563
def ms564 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2050, 66, 2177]
theorem n564 : Done ms564 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok564
def ms565 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2050, 66]
theorem n565 : Done ms565 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n562
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n563
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n563
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n563
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n563
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n564
def ms566 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2050, 70]
theorem n566 : Done ms566 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok566
def ms567 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2050, 1090]
theorem n567 : Done ms567 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok567
def ms568 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2050]
theorem n568 : Done ms568 := by
  apply Done.branch 1 6 [66, 70, 74, 82, 98, 1090] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n565
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n566
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n566
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n566
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n566
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n567
def ms569 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2054, 266]
theorem n569 : Done ms569 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok569
def ms570 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2054]
theorem n570 : Done ms570 := by
  apply Done.branch 1 8 [258, 266, 274, 290] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n318
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n569
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n569
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n569
def ms571 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2306, 133]
theorem n571 : Done ms571 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok571
def ms572 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2306, 2177]
theorem n572 : Done ms572 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok572
def ms573 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112, 2306]
theorem n573 : Done ms573 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ba768543210 (by decide +kernel) n530
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n571
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n571
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n571
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n571
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n572
def ms574 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2112]
theorem n574 : Done ms574 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n568
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n570
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n570
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n570
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n570
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n573
def ms575 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2114, 129]
theorem n575 : Done ms575 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok575
end EFLPairProof16
