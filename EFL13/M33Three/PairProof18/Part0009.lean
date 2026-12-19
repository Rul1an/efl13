module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0008
public import EFL13.M33Three.Words18.Part0005
public import EFL13.M33Three.Words18.Part0006
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms576 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 137, 68]
theorem n576 : Done ms576 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n574
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n575
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n575
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n575
def ms577 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 137, 580]
theorem n577 : Done ms577 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok577
def ms578 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 137]
theorem n578 : Done ms578 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n576
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n577
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n577
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n577
def ms579 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 648, 261]
theorem n579 : Done ms579 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok579
def ms580 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 648, 772]
theorem n580 : Done ms580 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok580
def ms581 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 648, 1284]
theorem n581 : Done ms581 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok581
def ms582 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33, 648]
theorem n582 : Done ms582 := by
  apply Done.branch 2 8 [260, 261, 262, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n569
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n579
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n579
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n580
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n581
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n581
def ms583 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 33]
theorem n583 : Done ms583 := by
  apply Done.branch 3 7 [136, 137, 138, 648, 1160, 2184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n570
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n578
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n578
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n582
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n582
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n582
def ms584 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 68, 272, 258, 9]
theorem n584 : Done ms584 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok584
def ms585 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 68, 272, 258, 521]
theorem n585 : Done ms585 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok585
def ms586 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 68, 272, 258]
theorem n586 : Done ms586 := by
  apply Done.branch 0 3 [9, 521, 1033, 2057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n584
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n585
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n585
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n585
def ms587 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 68, 272, 262]
theorem n587 : Done ms587 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok587
def ms588 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 68, 272, 770]
theorem n588 : Done ms588 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok588
def ms589 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 68, 272]
theorem n589 : Done ms589 := by
  apply Done.branch 1 8 [258, 262, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n586
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n587
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n588
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n588
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n588
def ms590 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 68, 784]
theorem n590 : Done ms590 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok590
def ms591 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 68]
theorem n591 : Done ms591 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n589
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n590
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n590
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n590
def ms592 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 580, 72]
theorem n592 : Done ms592 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok592
def ms593 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 580, 1096]
theorem n593 : Done ms593 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok593
def ms594 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161, 580]
theorem n594 : Done ms594 := by
  apply Done.branch 3 6 [72, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n592
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n593
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n593
def ms595 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 161]
theorem n595 : Done ms595 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n591
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n594
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n594
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n594
def ms596 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026, 2049, 2050, 1025]
theorem n596 : Done ms596 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok596
def ms597 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026, 2049, 2050, 1029]
theorem n597 : Done ms597 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok597
def ms598 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026, 2049, 2050, 1153]
theorem n598 : Done ms598 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok598
def ms599 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026, 2049, 2050]
theorem n599 : Done ms599 := by
  apply Done.branch 0 10 [1025, 1029, 1033, 1153, 1281] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n596
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n597
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n597
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n598
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n598
def ms600 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026, 2049, 2054]
theorem n600 : Done ms600 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok600
def ms601 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026, 2049, 2178]
theorem n601 : Done ms601 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok601
def ms602 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026, 2049]
theorem n602 : Done ms602 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n599
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n600
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n600
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n601
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n601
def ms603 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026, 2053]
theorem n603 : Done ms603 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok603
def ms604 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026, 2177]
theorem n604 : Done ms604 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok604
def ms605 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1026]
theorem n605 : Done ms605 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n602
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n603
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n603
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n604
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n604
def ms606 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1030]
theorem n606 : Done ms606 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok606
def ms607 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545, 1154]
theorem n607 : Done ms607 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok607
def ms608 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18, 545]
theorem n608 : Done ms608 := by
  apply Done.branch 1 10 [1026, 1030, 1034, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n605
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n606
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n606
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n607
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n607
def ms609 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 18]
theorem n609 : Done ms609 := by
  apply Done.branch 0 5 [33, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n583
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n595
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n595
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n608
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n608
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n608
def ms610 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 72, 257, 288, 10]
theorem n610 : Done ms610 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok610
def ms611 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 72, 257, 288, 522]
theorem n611 : Done ms611 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok611
def ms612 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 72, 257, 288]
theorem n612 : Done ms612 := by
  apply Done.branch 1 3 [10, 522, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n610
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n611
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n611
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n611
def ms613 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 72, 257, 800]
theorem n613 : Done ms613 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok613
def ms614 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 72, 257]
theorem n614 : Done ms614 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n612
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n613
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n613
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n613
def ms615 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 72, 289]
theorem n615 : Done ms615 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok615
def ms616 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 72, 769]
theorem n616 : Done ms616 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok616
def ms617 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 72]
theorem n617 : Done ms617 := by
  apply Done.branch 0 8 [257, 289, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n614
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n615
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n616
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n616
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n616
def ms618 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 584, 257]
theorem n618 : Done ms618 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok618
def ms619 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 584, 289]
theorem n619 : Done ms619 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok619
def ms620 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 584, 769]
theorem n620 : Done ms620 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok620
def ms621 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 584, 1281]
theorem n621 : Done ms621 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok621
def ms622 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5, 584]
theorem n622 : Done ms622 := by
  apply Done.branch 0 8 [257, 289, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n618
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n619
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n620
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n621
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n621
def ms623 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 5]
theorem n623 : Done ms623 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n617
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n622
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n622
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n622
def ms624 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 261, 72]
theorem n624 : Done ms624 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok624
def ms625 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 261, 584]
theorem n625 : Done ms625 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok625
def ms626 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 261]
theorem n626 : Done ms626 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n624
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n625
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n625
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n625
def ms627 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 517, 257, 68]
theorem n627 : Done ms627 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok627
def ms628 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 517, 257, 1092]
theorem n628 : Done ms628 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok628
def ms629 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 517, 257]
theorem n629 : Done ms629 := by
  apply Done.branch 2 6 [68, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n627
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n628
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n628
def ms630 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 517, 289]
theorem n630 : Done ms630 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok630
def ms631 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 517, 1281]
theorem n631 : Done ms631 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok631
def ms632 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146, 517]
theorem n632 : Done ms632 := by
  apply Done.branch 0 8 [257, 289, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n629
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n630
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n631
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n631
def ms633 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 146]
theorem n633 : Done ms633 := by
  apply Done.branch 0 2 [5, 261, 517, 1029, 2053] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n623
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n626
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n632
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n632
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n632
def ms634 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 161, 272, 6]
theorem n634 : Done ms634 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok634
def ms635 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 161, 272, 262]
theorem n635 : Done ms635 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok635
def ms636 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 161, 272, 1030]
theorem n636 : Done ms636 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok636
def ms637 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 161, 272]
theorem n637 : Done ms637 := by
  apply Done.branch 1 2 [6, 262, 1030, 2054] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n634
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n635
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n636
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n636
def ms638 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 161, 1296]
theorem n638 : Done ms638 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok638
def ms639 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 161]
theorem n639 : Done ms639 := by
  apply Done.branch 4 8 [272, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n637
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n638
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n638
end EFLPairProof18
