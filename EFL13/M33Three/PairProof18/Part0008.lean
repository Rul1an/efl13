module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0007
public import EFL13.M33Three.Words18.Part0004
public import EFL13.M33Three.Words18.Part0005
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms512 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9]
theorem n512 : Done ms512 := by
  apply Done.branch 1 3 [10, 74, 138, 266, 522, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n474
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n511
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n511
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n511
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n511
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n511
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n511
def ms513 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138, 260, 96, 144]
theorem n513 : Done ms513 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok513
def ms514 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138, 260, 96, 656]
theorem n514 : Done ms514 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok514
def ms515 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138, 260, 96]
theorem n515 : Done ms515 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n513
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n514
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n514
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n514
def ms516 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138, 260, 608]
theorem n516 : Done ms516 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok516
def ms517 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138, 260]
theorem n517 : Done ms517 := by
  apply Done.branch 5 6 [96, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n515
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n516
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n516
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n516
def ms518 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138, 772, 272]
theorem n518 : Done ms518 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok518
def ms519 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138, 772, 274]
theorem n519 : Done ms519 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok519
def ms520 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138, 772, 1296]
theorem n520 : Done ms520 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok520
def ms521 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138, 772]
theorem n521 : Done ms521 := by
  apply Done.branch 4 8 [272, 274, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n518
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n519
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n520
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n520
def ms522 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 138]
theorem n522 : Done ms522 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n517
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n521
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n521
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n521
def ms523 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 160, 258, 272]
theorem n523 : Done ms523 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok523
def ms524 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 160, 258, 784]
theorem n524 : Done ms524 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok524
def ms525 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 160, 258, 1296]
theorem n525 : Done ms525 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok525
def ms526 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 160, 258]
theorem n526 : Done ms526 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n523
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n524
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n525
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n525
def ms527 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 160, 274]
theorem n527 : Done ms527 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok527
def ms528 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 160, 1282]
theorem n528 : Done ms528 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok528
def ms529 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 160]
theorem n529 : Done ms529 := by
  apply Done.branch 1 8 [258, 274, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n526
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n527
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n528
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n528
def ms530 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 161]
theorem n530 : Done ms530 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok530
def ms531 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 672]
theorem n531 : Done ms531 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok531
def ms532 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264, 1184]
theorem n532 : Done ms532 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok532
def ms533 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 264]
theorem n533 : Done ms533 := by
  apply Done.branch 5 7 [160, 161, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n529
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n530
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n531
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n532
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n532
def ms534 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 1288, 2049]
theorem n534 : Done ms534 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok534
def ms535 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 1288, 2081]
theorem n535 : Done ms535 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok535
def ms536 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 1288, 2177]
theorem n536 : Done ms536 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok536
def ms537 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 1288, 2305]
theorem n537 : Done ms537 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok537
def ms538 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130, 1288]
theorem n538 : Done ms538 := by
  apply Done.branch 0 11 [2049, 2081, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n534
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n535
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n536
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n537
def ms539 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 130]
theorem n539 : Done ms539 := by
  apply Done.branch 3 8 [264, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n533
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n538
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n538
def ms540 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 146, 258, 288]
theorem n540 : Done ms540 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok540
def ms541 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 146, 258, 289]
theorem n541 : Done ms541 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok541
def ms542 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 146, 258, 800]
theorem n542 : Done ms542 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok542
def ms543 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 146, 258, 1312]
theorem n543 : Done ms543 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok543
def ms544 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 146, 258]
theorem n544 : Done ms544 := by
  apply Done.branch 5 8 [288, 289, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n540
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n541
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n542
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n543
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n543
def ms545 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 146, 1282]
theorem n545 : Done ms545 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok545
def ms546 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 146]
theorem n546 : Done ms546 := by
  apply Done.branch 1 8 [258, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n544
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n545
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n545
def ms547 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522, 1154]
theorem n547 : Done ms547 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok547
def ms548 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73, 522]
theorem n548 : Done ms548 := by
  apply Done.branch 1 7 [130, 146, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n539
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n546
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n547
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n547
def ms549 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 73]
theorem n549 : Done ms549 := by
  apply Done.branch 1 3 [10, 138, 266, 522, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n511
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n522
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n522
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n548
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n548
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n548
def ms550 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7]
theorem n550 : Done ms550 := by
  apply Done.branch 0 3 [9, 73, 137, 265, 521, 1033, 2057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n512
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n549
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n549
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n549
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n549
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n549
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n549
def ms551 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 260, 129, 258, 68, 9]
theorem n551 : Done ms551 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok551
def ms552 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 260, 129, 258, 68, 521]
theorem n552 : Done ms552 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok552
def ms553 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 260, 129, 258, 68]
theorem n553 : Done ms553 := by
  apply Done.branch 0 3 [9, 521, 1033, 2057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n551
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n552
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n552
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n552
def ms554 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 260, 129, 258, 580]
theorem n554 : Done ms554 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok554
def ms555 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 260, 129, 258]
theorem n555 : Done ms555 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n553
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n554
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n554
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n554
def ms556 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 260, 129, 770]
theorem n556 : Done ms556 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok556
def ms557 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 260, 129]
theorem n557 : Done ms557 := by
  apply Done.branch 1 8 [258, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n555
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n556
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n556
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n556
def ms558 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 260, 641]
theorem n558 : Done ms558 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok558
def ms559 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 260]
theorem n559 : Done ms559 := by
  apply Done.branch 0 7 [129, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n557
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n558
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n558
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n558
def ms560 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 261, 130, 72]
theorem n560 : Done ms560 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok560
def ms561 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 261, 130, 584]
theorem n561 : Done ms561 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok561
def ms562 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 261, 130]
theorem n562 : Done ms562 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n560
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n561
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n561
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n561
def ms563 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 261, 642]
theorem n563 : Done ms563 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok563
def ms564 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 261]
theorem n564 : Done ms564 := by
  apply Done.branch 1 7 [130, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n562
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n563
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n563
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n563
def ms565 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 772, 257, 6]
theorem n565 : Done ms565 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok565
def ms566 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 772, 257, 1030]
theorem n566 : Done ms566 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok566
def ms567 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 772, 257]
theorem n567 : Done ms567 := by
  apply Done.branch 1 2 [6, 1030, 2054] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n565
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n566
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n566
def ms568 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 772, 1281]
theorem n568 : Done ms568 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok568
def ms569 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136, 772]
theorem n569 : Done ms569 := by
  apply Done.branch 0 8 [257, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n567
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n568
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n568
def ms570 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 136]
theorem n570 : Done ms570 := by
  apply Done.branch 2 8 [260, 261, 262, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n559
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n564
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n564
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n569
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n569
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n569
def ms571 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 137, 68, 272, 258]
theorem n571 : Done ms571 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok571
def ms572 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 137, 68, 272, 262]
theorem n572 : Done ms572 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok572
def ms573 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 137, 68, 272, 770]
theorem n573 : Done ms573 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok573
def ms574 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 137, 68, 272]
theorem n574 : Done ms574 := by
  apply Done.branch 1 8 [258, 262, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n571
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n572
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n573
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n573
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n573
def ms575 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 137, 68, 784]
theorem n575 : Done ms575 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok575
end EFLPairProof18
