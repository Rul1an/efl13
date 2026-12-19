module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0009
public import EFL13.M33Three.Words16.Part0005
public import EFL13.M33Three.Words16.Part0006
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms640 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 17, 34]
theorem n640 : Done ms640 := by
  apply Done.branch 1 4 [18, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n638
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n639
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n639
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n639
def ms641 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 17, 546]
theorem n641 : Done ms641 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok641
def ms642 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 17]
theorem n642 : Done ms642 := by
  apply Done.branch 1 5 [34, 546, 1058, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n640
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n641
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n641
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n641
def ms643 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 529, 18]
theorem n643 : Done ms643 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok643
def ms644 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 529, 1042]
theorem n644 : Done ms644 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok644
def ms645 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129, 529]
theorem n645 : Done ms645 := by
  apply Done.branch 1 4 [18, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n643
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n644
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n644
def ms646 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 129]
theorem n646 : Done ms646 := by
  apply Done.branch 0 4 [17, 529, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n642
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n645
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n645
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n645
def ms647 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 145, 34, 33]
theorem n647 : Done ms647 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok647
def ms648 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 145, 34, 545]
theorem n648 : Done ms648 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok648
def ms649 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 145, 34]
theorem n649 : Done ms649 := by
  apply Done.branch 0 5 [33, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n647
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n648
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n648
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n648
def ms650 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 145, 546]
theorem n650 : Done ms650 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok650
def ms651 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 145]
theorem n651 : Done ms651 := by
  apply Done.branch 1 5 [34, 546, 1058, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n649
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n650
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n650
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n650
def ms652 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 641, 17, 33]
theorem n652 : Done ms652 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok652
def ms653 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 641, 17, 1057]
theorem n653 : Done ms653 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok653
def ms654 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 641, 17]
theorem n654 : Done ms654 := by
  apply Done.branch 0 5 [33, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n652
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n653
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n653
def ms655 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 641, 1041]
theorem n655 : Done ms655 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok655
def ms656 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66, 641]
theorem n656 : Done ms656 := by
  apply Done.branch 0 4 [17, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n654
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n655
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n655
def ms657 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 66]
theorem n657 : Done ms657 := by
  apply Done.branch 0 7 [129, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n646
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n651
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n651
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n656
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n656
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n656
def ms658 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 82, 33, 132, 257]
theorem n658 : Done ms658 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok658
def ms659 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 82, 33, 132, 265]
theorem n659 : Done ms659 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok659
def ms660 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 82, 33, 132, 769]
theorem n660 : Done ms660 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok660
def ms661 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 82, 33, 132]
theorem n661 : Done ms661 := by
  apply Done.branch 0 8 [257, 265, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n658
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n659
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n660
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n660
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n660
def ms662 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 82, 33, 644]
theorem n662 : Done ms662 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok662
def ms663 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 82, 33]
theorem n663 : Done ms663 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n661
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n662
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n662
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n662
def ms664 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 82, 161]
theorem n664 : Done ms664 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok664
def ms665 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 82, 545]
theorem n665 : Done ms665 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok665
def ms666 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 82]
theorem n666 : Done ms666 := by
  apply Done.branch 0 5 [33, 161, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n663
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n664
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n665
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n665
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n665
def ms667 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 578, 145]
theorem n667 : Done ms667 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok667
def ms668 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 578, 641]
theorem n668 : Done ms668 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok668
def ms669 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 578, 1153]
theorem n669 : Done ms669 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok669
def ms670 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288, 578]
theorem n670 : Done ms670 := by
  apply Done.branch 0 7 [129, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n656
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n667
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n667
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n668
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n669
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n669
def ms671 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 288]
theorem n671 : Done ms671 := by
  apply Done.branch 1 6 [66, 82, 98, 578, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n657
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n666
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n666
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n670
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n670
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n670
def ms672 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289, 18, 72, 132, 80]
theorem n672 : Done ms672 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok672
def ms673 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289, 18, 72, 132, 592]
theorem n673 : Done ms673 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok673
def ms674 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289, 18, 72, 132]
theorem n674 : Done ms674 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n672
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n673
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n673
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n673
def ms675 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289, 18, 72, 644]
theorem n675 : Done ms675 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok675
def ms676 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289, 18, 72]
theorem n676 : Done ms676 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n674
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n675
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n675
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n675
def ms677 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289, 18, 584]
theorem n677 : Done ms677 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok677
def ms678 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289, 18]
theorem n678 : Done ms678 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n676
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n677
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n677
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n677
def ms679 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289, 82]
theorem n679 : Done ms679 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok679
def ms680 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289, 530]
theorem n680 : Done ms680 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok680
def ms681 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 289]
theorem n681 : Done ms681 := by
  apply Done.branch 1 4 [18, 82, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n678
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n679
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n680
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n680
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n680
def ms682 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800, 1040, 2064, 1056]
theorem n682 : Done ms682 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok682
def ms683 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800, 1040, 2064, 1057]
theorem n683 : Done ms683 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok683
def ms684 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800, 1040, 2064, 1120]
theorem n684 : Done ms684 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok684
def ms685 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800, 1040, 2064]
theorem n685 : Done ms685 := by
  apply Done.branch 5 10 [1056, 1057, 1058, 1120, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n682
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n683
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n683
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n684
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n684
def ms686 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800, 1040, 2065]
theorem n686 : Done ms686 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok686
def ms687 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800, 1040, 2128]
theorem n687 : Done ms687 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok687
def ms688 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800, 1040]
theorem n688 : Done ms688 := by
  apply Done.branch 4 11 [2064, 2065, 2066, 2128, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n685
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n686
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n686
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n687
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n687
def ms689 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800, 1041]
theorem n689 : Done ms689 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok689
def ms690 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800, 1104]
theorem n690 : Done ms690 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok690
def ms691 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272, 800]
theorem n691 : Done ms691 := by
  apply Done.branch 4 10 [1040, 1041, 1042, 1104, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n688
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n689
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n689
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n690
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n690
def ms692 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 272]
theorem n692 : Done ms692 := by
  apply Done.branch 5 8 [288, 289, 290, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n671
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n681
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n681
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n691
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n691
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n691
def ms693 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 273, 34, 608]
theorem n693 : Done ms693 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok693
def ms694 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 273, 34]
theorem n694 : Done ms694 := by
  apply Done.branch 5 6 [96, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9678423510 (by decide +kernel) n678
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n693
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n693
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n693
def ms695 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 273, 98]
theorem n695 : Done ms695 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok695
def ms696 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 273, 546]
theorem n696 : Done ms696 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok696
def ms697 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 273]
theorem n697 : Done ms697 := by
  apply Done.branch 1 5 [34, 98, 290, 546, 1058, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n694
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n695
  · exact Done.rename 0xcba9687254301 (by decide +kernel) n695
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n696
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n696
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n696
def ms698 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 784, 289, 82]
theorem n698 : Done ms698 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok698
def ms699 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 784, 289, 1042]
theorem n699 : Done ms699 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok699
def ms700 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 784, 289]
theorem n700 : Done ms700 := by
  apply Done.branch 1 4 [18, 82, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9678253410 (by decide +kernel) n693
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n698
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n699
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n699
def ms701 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 784, 1312]
theorem n701 : Done ms701 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok701
def ms702 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138, 784]
theorem n702 : Done ms702 := by
  apply Done.branch 5 8 [288, 289, 290, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n691
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n700
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n700
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n701
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n701
def ms703 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 138]
theorem n703 : Done ms703 := by
  apply Done.branch 4 8 [272, 273, 274, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n692
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n697
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n697
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n702
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n702
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n702
end EFLPairProof16
