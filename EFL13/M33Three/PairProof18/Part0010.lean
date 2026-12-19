module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0009
public import EFL13.M33Three.Words18.Part0006
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms640 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 545, 1025]
theorem n640 : Done ms640 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok640
def ms641 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 545, 1029]
theorem n641 : Done ms641 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok641
def ms642 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 545, 1153]
theorem n642 : Done ms642 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok642
def ms643 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 545]
theorem n643 : Done ms643 := by
  apply Done.branch 0 10 [1025, 1029, 1033, 1153, 1281] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n640
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n641
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n641
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n642
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n642
def ms644 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 1057, 2049]
theorem n644 : Done ms644 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok644
def ms645 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 1057, 2053]
theorem n645 : Done ms645 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok645
def ms646 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 1057, 2177]
theorem n646 : Done ms646 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok646
def ms647 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530, 1057]
theorem n647 : Done ms647 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n644
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n645
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n645
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n646
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n646
def ms648 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264, 530]
theorem n648 : Done ms648 := by
  apply Done.branch 0 5 [33, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n608
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n639
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n639
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n643
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n647
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n647
def ms649 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 264]
theorem n649 : Done ms649 := by
  apply Done.branch 1 4 [18, 146, 274, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n609
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n633
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n633
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n648
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n648
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n648
def ms650 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 288, 6, 130, 10]
theorem n650 : Done ms650 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok650
def ms651 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 288, 6, 130, 522]
theorem n651 : Done ms651 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok651
def ms652 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 288, 6, 130]
theorem n652 : Done ms652 := by
  apply Done.branch 1 3 [10, 522, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n650
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n651
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n651
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n651
def ms653 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 288, 6, 138]
theorem n653 : Done ms653 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok653
def ms654 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 288, 6, 642]
theorem n654 : Done ms654 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok654
def ms655 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 288, 6]
theorem n655 : Done ms655 := by
  apply Done.branch 1 7 [130, 138, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n652
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n653
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n654
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n654
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n654
def ms656 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 288, 262]
theorem n656 : Done ms656 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok656
def ms657 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 288, 518]
theorem n657 : Done ms657 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok657
def ms658 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 288]
theorem n658 : Done ms658 := by
  apply Done.branch 1 2 [6, 262, 518, 1030, 2054] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n655
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n656
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n657
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n657
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n657
def ms659 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 800, 96, 130]
theorem n659 : Done ms659 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok659
def ms660 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 800, 96, 138]
theorem n660 : Done ms660 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok660
def ms661 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 800, 96, 642]
theorem n661 : Done ms661 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok661
def ms662 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 800, 96, 1154]
theorem n662 : Done ms662 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok662
def ms663 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 800, 96]
theorem n663 : Done ms663 := by
  apply Done.branch 1 7 [130, 138, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n659
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n660
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n661
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n662
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n662
def ms664 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 800, 1120]
theorem n664 : Done ms664 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok664
def ms665 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68, 800]
theorem n665 : Done ms665 := by
  apply Done.branch 5 6 [96, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n663
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n664
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n664
def ms666 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 68]
theorem n666 : Done ms666 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n658
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n665
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n665
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n665
def ms667 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 580, 96, 130]
theorem n667 : Done ms667 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok667
def ms668 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 580, 96, 138]
theorem n668 : Done ms668 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok668
def ms669 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 580, 96, 642]
theorem n669 : Done ms669 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok669
def ms670 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 580, 96, 1154]
theorem n670 : Done ms670 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok670
def ms671 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 580, 96]
theorem n671 : Done ms671 := by
  apply Done.branch 1 7 [130, 138, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n667
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n668
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n669
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n670
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n670
def ms672 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 580, 1120]
theorem n672 : Done ms672 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok672
def ms673 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144, 580]
theorem n673 : Done ms673 := by
  apply Done.branch 5 6 [96, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n671
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n672
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n672
def ms674 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 144]
theorem n674 : Done ms674 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n666
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n673
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n673
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n673
def ms675 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 146, 68, 288]
theorem n675 : Done ms675 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok675
def ms676 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 146, 68, 800]
theorem n676 : Done ms676 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok676
def ms677 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 146, 68]
theorem n677 : Done ms677 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n675
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n676
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n676
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n676
def ms678 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 146, 580]
theorem n678 : Done ms678 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok678
def ms679 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 146]
theorem n679 : Done ms679 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n677
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n678
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n678
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n678
def ms680 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 656, 80, 6]
theorem n680 : Done ms680 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok680
def ms681 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 656, 80, 262]
theorem n681 : Done ms681 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok681
def ms682 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 656, 80, 518]
theorem n682 : Done ms682 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok682
def ms683 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 656, 80, 1030]
theorem n683 : Done ms683 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok683
def ms684 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 656, 80]
theorem n684 : Done ms684 := by
  apply Done.branch 1 2 [6, 262, 518, 1030, 2054] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n680
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n681
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n682
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n683
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n683
def ms685 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 656, 1104]
theorem n685 : Done ms685 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok685
def ms686 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265, 656]
theorem n686 : Done ms686 := by
  apply Done.branch 4 6 [80, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n684
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n685
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n685
def ms687 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 265]
theorem n687 : Done ms687 := by
  apply Done.branch 4 7 [144, 146, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n674
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n679
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n686
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n686
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n686
def ms688 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1152, 2176, 1280]
theorem n688 : Done ms688 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok688
def ms689 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1152, 2176, 1281]
theorem n689 : Done ms689 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok689
def ms690 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1152, 2176, 1296]
theorem n690 : Done ms690 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok690
def ms691 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1152, 2176]
theorem n691 : Done ms691 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n688
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n689
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n689
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n690
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n690
def ms692 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1152, 2177]
theorem n692 : Done ms692 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok692
def ms693 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1152, 2192]
theorem n693 : Done ms693 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok693
def ms694 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1152]
theorem n694 : Done ms694 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n691
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n692
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n692
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n693
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n693
def ms695 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1153]
theorem n695 : Done ms695 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok695
def ms696 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1168, 257]
theorem n696 : Done ms696 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok696
def ms697 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1168, 289]
theorem n697 : Done ms697 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok697
def ms698 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1168, 1281]
theorem n698 : Done ms698 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok698
def ms699 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1168, 2305]
theorem n699 : Done ms699 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok699
def ms700 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260, 1168]
theorem n700 : Done ms700 := by
  apply Done.branch 0 8 [257, 289, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n696
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n697
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n698
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n699
def ms701 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 260]
theorem n701 : Done ms701 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n694
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n695
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n695
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n700
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n700
def ms702 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 261, 10, 288, 72]
theorem n702 : Done ms702 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok702
def ms703 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 261, 10, 288, 1096]
theorem n703 : Done ms703 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok703
end EFLPairProof18
