module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0008
public import EFL13.M33Three.WordsVijfVrij.Part0004
public import EFL13.M33Three.WordsVijfVrij.Part0005
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms576 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 520, 136, 1072]
theorem n576 : Done ms576 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok576
def ms577 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 520, 136, 4144]
theorem n577 : Done ms577 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok577
def ms578 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 520, 136]
theorem n578 : Done ms578 := by
  apply Done.branch 4 5 [48, 1072, 2096, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n575
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n576
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n576
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n577
def ms579 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 520, 1160]
theorem n579 : Done ms579 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok579
def ms580 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 520, 4232]
theorem n580 : Done ms580 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok580
def ms581 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 520]
theorem n581 : Done ms581 := by
  apply Done.branch 3 7 [136, 1160, 2184, 4232] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n578
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n579
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n579
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n580
def ms582 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 648, 48]
theorem n582 : Done ms582 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok582
def ms583 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 648, 1072]
theorem n583 : Done ms583 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok583
def ms584 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 648, 4144]
theorem n584 : Done ms584 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok584
def ms585 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 648]
theorem n585 : Done ms585 := by
  apply Done.branch 4 5 [48, 1072, 2096, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n582
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n583
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n583
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n584
def ms586 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544]
theorem n586 : Done ms586 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n581
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n585
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n585
def ms587 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 552, 80]
theorem n587 : Done ms587 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok587
def ms588 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 552, 1104]
theorem n588 : Done ms588 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok588
def ms589 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 552, 4176]
theorem n589 : Done ms589 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok589
def ms590 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 552]
theorem n590 : Done ms590 := by
  apply Done.branch 4 6 [80, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n587
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n588
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n588
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n589
def ms591 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514]
theorem n591 : Done ms591 := by
  apply Done.branch 5 9 [544, 552, 560] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n586
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n590
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n590
def ms592 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 642, 544, 40]
theorem n592 : Done ms592 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok592
def ms593 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 642, 544, 1064]
theorem n593 : Done ms593 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok593
def ms594 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 642, 544, 4136]
theorem n594 : Done ms594 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok594
def ms595 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 642, 544]
theorem n595 : Done ms595 := by
  apply Done.branch 3 5 [40, 1064, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n592
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n593
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n593
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n594
def ms596 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 642, 552]
theorem n596 : Done ms596 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok596
def ms597 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 642]
theorem n597 : Done ms597 := by
  apply Done.branch 5 9 [544, 552, 560] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n595
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n596
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n596
def ms598 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580]
theorem n598 : Done ms598 := by
  apply Done.branch 1 9 [514, 642, 770] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n591
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n597
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n597
def ms599 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34]
theorem n599 : Done ms599 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116, 4164] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n574
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n598
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n598
  · exact Done.rename 0xb9ca876543210 (by decide +kernel) n598
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n598
def ms600 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4112, 528, 4098, 1028]
theorem n600 : Done ms600 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok600
def ms601 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4112, 528, 4098, 1060]
theorem n601 : Done ms601 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok601
def ms602 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4112, 528, 4098, 1092]
theorem n602 : Done ms602 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok602
def ms603 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4112, 528, 4098]
theorem n603 : Done ms603 := by
  apply Done.branch 2 10 [1028, 1060, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n600
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n601
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n602
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n602
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n602
def ms604 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4112, 528, 4162]
theorem n604 : Done ms604 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok604
def ms605 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4112, 528]
theorem n605 : Done ms605 := by
  apply Done.branch 1 12 [4098, 4162, 4226, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n603
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n604
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n604
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n604
def ms606 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4112, 592]
theorem n606 : Done ms606 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok606
def ms607 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4112]
theorem n607 : Done ms607 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n605
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n606
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n606
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n606
def ms608 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4144]
theorem n608 : Done ms608 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok608
def ms609 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050, 4176]
theorem n609 : Done ms609 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok609
def ms610 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2050]
theorem n610 : Done ms610 := by
  apply Done.branch 4 12 [4112, 4144, 4176, 4240, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n607
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n608
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n609
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n609
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n609
def ms611 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2114, 1152]
theorem n611 : Done ms611 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok611
def ms612 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2114, 1156]
theorem n612 : Done ms612 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok612
def ms613 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2114, 1168]
theorem n613 : Done ms613 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok613
def ms614 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520, 2114]
theorem n614 : Done ms614 := by
  apply Done.branch 7 10 [1152, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n611
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n612
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n612
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n613
def ms615 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 520]
theorem n615 : Done ms615 := by
  apply Done.branch 1 11 [2050, 2114, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n610
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n614
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n614
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n614
def ms616 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 584, 528, 1088, 2056]
theorem n616 : Done ms616 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok616
def ms617 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 584, 528, 1088, 2088]
theorem n617 : Done ms617 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok617
def ms618 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 584, 528, 1088, 2184]
theorem n618 : Done ms618 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok618
def ms619 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 584, 528, 1088]
theorem n619 : Done ms619 := by
  apply Done.branch 3 11 [2056, 2088, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n616
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n617
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n618
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n618
def ms620 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 584, 528, 1092]
theorem n620 : Done ms620 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok620
def ms621 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 584, 528]
theorem n621 : Done ms621 := by
  apply Done.branch 6 10 [1088, 1092, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n619
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n620
  · exact Done.rename 0xcba9876523410 (by decide +kernel) n620
def ms622 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 584, 656]
theorem n622 : Done ms622 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok622
def ms623 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026, 584]
theorem n623 : Done ms623 := by
  apply Done.branch 4 9 [528, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n621
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n622
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n622
def ms624 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1026]
theorem n624 : Done ms624 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n615
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n623
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n623
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n623
def ms625 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090, 640, 768, 2050, 2080]
theorem n625 : Done ms625 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok625
def ms626 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090, 640, 768, 2050, 2084]
theorem n626 : Done ms626 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok626
def ms627 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090, 640, 768, 2050, 2088]
theorem n627 : Done ms627 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok627
def ms628 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090, 640, 768, 2050]
theorem n628 : Done ms628 := by
  apply Done.branch 5 11 [2080, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n625
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n626
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n627
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n627
def ms629 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090, 640, 768, 2178]
theorem n629 : Done ms629 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok629
def ms630 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090, 640, 768]
theorem n630 : Done ms630 := by
  apply Done.branch 1 11 [2050, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n628
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n629
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n629
def ms631 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090, 640, 776]
theorem n631 : Done ms631 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok631
def ms632 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090, 640]
theorem n632 : Done ms632 := by
  apply Done.branch 8 9 [768, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n630
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n631
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n631
def ms633 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090, 648]
theorem n633 : Done ms633 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok633
def ms634 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516, 1090]
theorem n634 : Done ms634 := by
  apply Done.branch 7 9 [640, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n632
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n633
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n633
def ms635 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 516]
theorem n635 : Done ms635 := by
  apply Done.branch 1 10 [1026, 1090, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n624
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n634
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n634
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n634
def ms636 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 580, 1032, 2064]
theorem n636 : Done ms636 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok636
def ms637 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 580, 1032, 2096]
theorem n637 : Done ms637 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok637
def ms638 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 580, 1032, 2192]
theorem n638 : Done ms638 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok638
def ms639 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 580, 1032]
theorem n639 : Done ms639 := by
  apply Done.branch 4 11 [2064, 2096, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n636
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n637
  · exact Done.rename 0xcba9875643120 (by decide +kernel) n637
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n638
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n638
end EFLPairProofVijfVrij
