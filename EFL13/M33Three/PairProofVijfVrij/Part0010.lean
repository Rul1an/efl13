module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0009
public import EFL13.M33Three.WordsVijfVrij.Part0005
public import EFL13.M33Three.WordsVijfVrij.Part0006
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms640 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 580, 1064]
theorem n640 : Done ms640 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok640
def ms641 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 580, 1160]
theorem n641 : Done ms641 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok641
def ms642 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546, 580]
theorem n642 : Done ms642 := by
  apply Done.branch 3 10 [1032, 1064, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n639
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n640
  · exact Done.rename 0xcba9875643120 (by decide +kernel) n640
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n641
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n641
def ms643 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 546]
theorem n643 : Done ms643 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n635
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n642
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n642
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n642
def ms644 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609]
theorem n644 : Done ms644 := by
  apply Done.branch 1 5 [34, 546, 1058, 2082, 4130] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n599
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n643
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n643
  · exact Done.rename 0xb9ca876543210 (by decide +kernel) n643
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n643
def ms645 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 144, 260, 40, 80]
theorem n645 : Done ms645 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok645
def ms646 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 144, 260, 40, 592]
theorem n646 : Done ms646 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok646
def ms647 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 144, 260, 40]
theorem n647 : Done ms647 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n645
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n646
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n646
  · exact Done.rename 0xb9ca876543201 (by decide +kernel) n646
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n646
def ms648 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 144, 260, 552]
theorem n648 : Done ms648 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok648
def ms649 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 144, 260]
theorem n649 : Done ms649 := by
  apply Done.branch 3 5 [40, 552, 1064, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n647
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n648
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n648
  · exact Done.rename 0xb9ca876543201 (by decide +kernel) n648
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n648
def ms650 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 144, 772]
theorem n650 : Done ms650 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok650
def ms651 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 144]
theorem n651 : Done ms651 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n649
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n650
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n650
  · exact Done.rename 0xb9ca876543201 (by decide +kernel) n650
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n650
def ms652 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656, 258, 34, 66, 272]
theorem n652 : Done ms652 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok652
def ms653 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656, 258, 34, 66, 1296]
theorem n653 : Done ms653 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok653
def ms654 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656, 258, 34, 66, 4368]
theorem n654 : Done ms654 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok654
def ms655 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656, 258, 34, 66]
theorem n655 : Done ms655 := by
  apply Done.branch 4 8 [272, 1296, 2320, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n652
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n653
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n653
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n654
def ms656 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656, 258, 34, 1090]
theorem n656 : Done ms656 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok656
def ms657 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656, 258, 34]
theorem n657 : Done ms657 := by
  apply Done.branch 1 6 [66, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n655
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n656
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n656
def ms658 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656, 258, 1058]
theorem n658 : Done ms658 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok658
def ms659 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656, 258]
theorem n659 : Done ms659 := by
  apply Done.branch 1 5 [34, 1058, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n657
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n658
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n658
def ms660 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656, 1282]
theorem n660 : Done ms660 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok660
def ms661 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72, 656]
theorem n661 : Done ms661 := by
  apply Done.branch 1 8 [258, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n659
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n660
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n660
def ms662 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 72]
theorem n662 : Done ms662 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n651
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n661
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n661
  · exact Done.rename 0xb9ca876543201 (by decide +kernel) n661
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n661
def ms663 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584, 130, 258, 516, 80]
theorem n663 : Done ms663 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok663
def ms664 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584, 130, 258, 516, 1104]
theorem n664 : Done ms664 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok664
def ms665 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584, 130, 258, 516, 4176]
theorem n665 : Done ms665 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok665
def ms666 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584, 130, 258, 516]
theorem n666 : Done ms666 := by
  apply Done.branch 4 6 [80, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n663
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n664
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n664
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n665
def ms667 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584, 130, 258, 644]
theorem n667 : Done ms667 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok667
def ms668 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584, 130, 258]
theorem n668 : Done ms668 := by
  apply Done.branch 2 9 [516, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n666
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n667
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n667
def ms669 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584, 130, 1282]
theorem n669 : Done ms669 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok669
def ms670 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584, 130]
theorem n670 : Done ms670 := by
  apply Done.branch 1 8 [258, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n668
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n669
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n669
def ms671 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584, 1154]
theorem n671 : Done ms671 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok671
def ms672 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36, 584]
theorem n672 : Done ms672 := by
  apply Done.branch 1 7 [130, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n670
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n671
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n671
def ms673 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 36]
theorem n673 : Done ms673 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n662
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n672
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n672
  · exact Done.rename 0xb9ca876543201 (by decide +kernel) n672
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n672
def ms674 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028, 528, 2052, 4100, 1032]
theorem n674 : Done ms674 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok674
def ms675 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028, 528, 2052, 4100, 1064]
theorem n675 : Done ms675 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok675
def ms676 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028, 528, 2052, 4100, 1096]
theorem n676 : Done ms676 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok676
def ms677 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028, 528, 2052, 4100]
theorem n677 : Done ms677 := by
  apply Done.branch 3 10 [1032, 1064, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n674
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n675
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n676
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n676
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n676
def ms678 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028, 528, 2052, 4164]
theorem n678 : Done ms678 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok678
def ms679 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028, 528, 2052]
theorem n679 : Done ms679 := by
  apply Done.branch 2 12 [4100, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n677
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n678
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n678
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n678
def ms680 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028, 528, 2116]
theorem n680 : Done ms680 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok680
def ms681 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028, 528]
theorem n681 : Done ms681 := by
  apply Done.branch 2 11 [2052, 2116, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n679
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n680
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n680
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n680
def ms682 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028, 592]
theorem n682 : Done ms682 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok682
def ms683 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1028]
theorem n683 : Done ms683 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n681
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n682
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n682
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n682
def ms684 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1092, 2052]
theorem n684 : Done ms684 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok684
def ms685 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1092, 2180]
theorem n685 : Done ms685 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok685
def ms686 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520, 1092]
theorem n686 : Done ms686 := by
  apply Done.branch 2 11 [2052, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n684
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n685
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n685
def ms687 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 520]
theorem n687 : Done ms687 := by
  apply Done.branch 2 10 [1028, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n683
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n686
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n686
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n686
def ms688 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 584, 1040]
theorem n688 : Done ms688 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok688
def ms689 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 584, 1072]
theorem n689 : Done ms689 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok689
def ms690 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 584, 1168]
theorem n690 : Done ms690 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok690
def ms691 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548, 584]
theorem n691 : Done ms691 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n688
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n689
  · exact Done.rename 0xcba9875642310 (by decide +kernel) n689
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n690
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n690
def ms692 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610, 548]
theorem n692 : Done ms692 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n687
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n691
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n691
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n691
def ms693 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4610]
theorem n693 : Done ms693 := by
  apply Done.branch 2 5 [36, 548, 1060, 2084, 4132] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n673
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n692
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n692
  · exact Done.rename 0xb9ca876543201 (by decide +kernel) n692
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n692
def ms694 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1280, 2112, 1152, 2304]
theorem n694 : Done ms694 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok694
def ms695 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1280, 2112, 1152, 2306]
theorem n695 : Done ms695 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok695
def ms696 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1280, 2112, 1152]
theorem n696 : Done ms696 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n694
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n695
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n695
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n695
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n695
def ms697 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1280, 2112, 1154]
theorem n697 : Done ms697 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok697
def ms698 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1280, 2112]
theorem n698 : Done ms698 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n696
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n697
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n697
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n697
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n697
def ms699 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1280, 2114, 2308]
theorem n699 : Done ms699 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok699
def ms700 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1280, 2114]
theorem n700 : Done ms700 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9687543210 (by decide +kernel) n697
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n699
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n699
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n699
def ms701 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1280]
theorem n701 : Done ms701 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n698
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n700
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n700
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n700
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n700
def ms702 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1282, 2308]
theorem n702 : Done ms702 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok702
def ms703 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176, 1282]
theorem n703 : Done ms703 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9687543210 (by decide +kernel) n700
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n702
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n702
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n702
end EFLPairProofVijfVrij
