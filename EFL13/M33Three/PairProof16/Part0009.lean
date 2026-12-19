module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0001
public import EFL13.M33Three.PairProof16.Part0002
public import EFL13.M33Three.PairProof16.Part0003
public import EFL13.M33Three.PairProof16.Part0004
public import EFL13.M33Three.PairProof16.Part0005
public import EFL13.M33Three.PairProof16.Part0006
public import EFL13.M33Three.PairProof16.Part0008
public import EFL13.M33Three.Words16.Part0005
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms576 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2114, 133]
theorem n576 : Done ms576 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok576
def ms577 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2114, 2177]
theorem n577 : Done ms577 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok577
def ms578 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2114]
theorem n578 : Done ms578 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n575
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n576
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n576
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n576
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n576
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n577
def ms579 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2116, 2050, 576]
theorem n579 : Done ms579 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok579
def ms580 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2116, 2050, 584]
theorem n580 : Done ms580 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok580
def ms581 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2116, 2050]
theorem n581 : Done ms581 := by
  apply Done.branch 6 9 [576, 584, 592, 608] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n579
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n580
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n580
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n580
def ms582 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2116, 2058]
theorem n582 : Done ms582 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok582
def ms583 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2116, 2306]
theorem n583 : Done ms583 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok583
def ms584 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281, 2116]
theorem n584 : Done ms584 := by
  apply Done.branch 1 11 [2050, 2058, 2066, 2082, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n581
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n582
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n582
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n582
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n583
def ms585 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 1281]
theorem n585 : Done ms585 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n574
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n578
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n584
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n584
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n584
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n584
def ms586 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642]
theorem n586 : Done ms586 := by
  apply Done.branch 0 8 [257, 261, 265, 273, 289, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n534
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n545
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n545
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n545
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n545
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n559
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n585
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n585
def ms587 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65]
theorem n587 : Done ms587 := by
  apply Done.branch 1 7 [130, 134, 138, 146, 162, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n326
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n435
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n435
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n435
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n435
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n586
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n586
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n586
def ms588 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 258, 66]
theorem n588 : Done ms588 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n114
  · exact Done.rename 0xcba9687542310 (by decide +kernel) n212
  · exact Done.rename 0xcba9687524310 (by decide +kernel) n212
  · exact Done.rename 0xcba9687254310 (by decide +kernel) n212
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n250
  · exact Done.rename 0xcb9a786543201 (by decide +kernel) n250
  · exact Done.rename 0xc9ba786543201 (by decide +kernel) n250
def ms589 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 258, 74, 137]
theorem n589 : Done ms589 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok589
def ms590 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 258, 74, 145]
theorem n590 : Done ms590 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok590
def ms591 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 258, 74]
theorem n591 : Done ms591 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9678542301 (by decide +kernel) n212
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n589
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n590
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n590
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n403
  · exact Done.rename 0xcb9a687543201 (by decide +kernel) n403
  · exact Done.rename 0xc9ba687543201 (by decide +kernel) n403
def ms592 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 258, 578, 1153]
theorem n592 : Done ms592 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok592
def ms593 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 258, 578]
theorem n593 : Done ms593 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9768543210 (by decide +kernel) n250
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n403
  · exact Done.rename 0xcba9678534210 (by decide +kernel) n403
  · exact Done.rename 0xcba9678354210 (by decide +kernel) n403
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n415
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n592
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n592
def ms594 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 258]
theorem n594 : Done ms594 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 578, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n588
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n591
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n591
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n591
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n593
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n593
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n593
def ms595 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 266, 129, 82]
theorem n595 : Done ms595 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok595
def ms596 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 266, 129]
theorem n596 : Done ms596 := by
  apply Done.branch 1 6 [66, 82, 98, 578, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n157
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n595
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n595
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n389
  · exact Done.rename 0xcb9a678543210 (by decide +kernel) n389
  · exact Done.rename 0xc9ba678543210 (by decide +kernel) n389
def ms597 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 266, 137]
theorem n597 : Done ms597 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok597
def ms598 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 266, 145]
theorem n598 : Done ms598 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok598
def ms599 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 266, 641]
theorem n599 : Done ms599 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok599
def ms600 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 266]
theorem n600 : Done ms600 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n596
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n597
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n598
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n598
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n599
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n599
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n599
def ms601 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 770, 129, 1090]
theorem n601 : Done ms601 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok601
def ms602 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 770, 129]
theorem n602 : Done ms602 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n172
  · exact Done.rename 0xcba9867542310 (by decide +kernel) n407
  · exact Done.rename 0xcba9867524310 (by decide +kernel) n407
  · exact Done.rename 0xcba9867254310 (by decide +kernel) n407
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n601
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n601
def ms603 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 770, 137]
theorem n603 : Done ms603 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok603
def ms604 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 770, 641, 74]
theorem n604 : Done ms604 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok604
def ms605 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 770, 641, 1090]
theorem n605 : Done ms605 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok605
def ms606 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 770, 641]
theorem n606 : Done ms606 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n268
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n604
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n604
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n604
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n605
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n605
def ms607 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 770, 1153]
theorem n607 : Done ms607 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok607
def ms608 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257, 770]
theorem n608 : Done ms608 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n602
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n603
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n603
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n603
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n606
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n607
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n607
def ms609 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 257]
theorem n609 : Done ms609 := by
  apply Done.branch 1 8 [258, 266, 274, 290, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n594
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n600
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n600
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n600
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n608
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n608
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n608
def ms610 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 274, 96, 160]
theorem n610 : Done ms610 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok610
def ms611 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 274, 96, 161]
theorem n611 : Done ms611 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok611
def ms612 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 274, 96, 672]
theorem n612 : Done ms612 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok612
def ms613 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 274, 96]
theorem n613 : Done ms613 := by
  apply Done.branch 5 7 [160, 161, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n610
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n611
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n612
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n612
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n612
def ms614 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 274, 98]
theorem n614 : Done ms614 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok614
def ms615 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 274, 608]
theorem n615 : Done ms615 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok615
def ms616 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 274]
theorem n616 : Done ms616 := by
  apply Done.branch 5 6 [96, 98, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n613
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n614
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n615
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n615
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n615
def ms617 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 770, 66, 129]
theorem n617 : Done ms617 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok617
def ms618 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 770, 66, 145]
theorem n618 : Done ms618 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok618
def ms619 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 770, 66, 641]
theorem n619 : Done ms619 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok619
def ms620 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 770, 66, 1153]
theorem n620 : Done ms620 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok620
def ms621 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 770, 66]
theorem n621 : Done ms621 := by
  apply Done.branch 0 7 [129, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n617
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n618
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n618
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n619
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n620
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n620
def ms622 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 770, 74]
theorem n622 : Done ms622 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok622
def ms623 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 770, 82]
theorem n623 : Done ms623 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok623
def ms624 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 770, 1090]
theorem n624 : Done ms624 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok624
def ms625 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265, 770]
theorem n625 : Done ms625 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n621
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n622
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n623
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n623
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n624
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n624
def ms626 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 265]
theorem n626 : Done ms626 := by
  apply Done.branch 1 8 [258, 274, 290, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n600
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n616
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n616
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n625
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n625
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n625
def ms627 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 769, 1282, 2112, 2176]
theorem n627 : Done ms627 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok627
def ms628 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 769, 1282, 2112, 2177]
theorem n628 : Done ms628 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok628
def ms629 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 769, 1282, 2112, 2184]
theorem n629 : Done ms629 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok629
def ms630 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 769, 1282, 2112]
theorem n630 : Done ms630 := by
  apply Done.branch 7 11 [2176, 2177, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n627
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n628
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n629
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n629
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n629
def ms631 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 769, 1282, 2114]
theorem n631 : Done ms631 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok631
def ms632 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 769, 1282, 2120]
theorem n632 : Done ms632 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok632
def ms633 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 769, 1282]
theorem n633 : Done ms633 := by
  apply Done.branch 6 11 [2112, 2114, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n630
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n631
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n632
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n632
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n632
def ms634 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134, 769]
theorem n634 : Done ms634 := by
  apply Done.branch 1 8 [258, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n608
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n625
  · exact Done.rename 0xcba9867534201 (by decide +kernel) n625
  · exact Done.rename 0xcba9867354201 (by decide +kernel) n625
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n633
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n633
def ms635 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 134]
theorem n635 : Done ms635 := by
  apply Done.branch 0 8 [257, 265, 273, 289, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n609
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n626
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n626
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n626
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n634
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n634
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n634
def ms636 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 17, 34, 18, 33]
theorem n636 : Done ms636 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok636
def ms637 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 17, 34, 18, 545]
theorem n637 : Done ms637 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok637
def ms638 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 17, 34, 18]
theorem n638 : Done ms638 := by
  apply Done.branch 0 5 [33, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n636
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n637
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n637
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n637
def ms639 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 17, 34, 530]
theorem n639 : Done ms639 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok639
end EFLPairProof16
