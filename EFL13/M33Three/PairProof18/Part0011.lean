module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0010
public import EFL13.M33Three.Words18.Part0006
public import EFL13.M33Three.Words18.Part0007
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms704 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 261, 10, 288]
theorem n704 : Done ms704 := by
  apply Done.branch 3 6 [72, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n702
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n703
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n703
def ms705 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 261, 10, 1312]
theorem n705 : Done ms705 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok705
def ms706 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 261, 10]
theorem n706 : Done ms706 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n704
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n705
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n705
def ms707 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 261, 1034]
theorem n707 : Done ms707 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok707
def ms708 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 261]
theorem n708 : Done ms708 := by
  apply Done.branch 1 3 [10, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n706
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n707
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n707
def ms709 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 1284, 2176]
theorem n709 : Done ms709 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok709
def ms710 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 1284, 2177]
theorem n710 : Done ms710 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok710
def ms711 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 1284, 2192]
theorem n711 : Done ms711 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok711
def ms712 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136, 1284]
theorem n712 : Done ms712 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n709
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n710
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n710
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n711
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n711
def ms713 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 136]
theorem n713 : Done ms713 := by
  apply Done.branch 2 8 [260, 261, 262, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n701
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n708
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n708
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n712
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n712
def ms714 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 272, 258, 10, 260]
theorem n714 : Done ms714 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok714
def ms715 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 272, 258, 10, 261]
theorem n715 : Done ms715 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok715
def ms716 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 272, 258, 10, 1284]
theorem n716 : Done ms716 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok716
def ms717 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 272, 258, 10]
theorem n717 : Done ms717 := by
  apply Done.branch 2 8 [260, 261, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n714
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n715
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n716
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n716
def ms718 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 272, 258, 1034]
theorem n718 : Done ms718 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok718
def ms719 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 272, 258]
theorem n719 : Done ms719 := by
  apply Done.branch 1 3 [10, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n717
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n718
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n718
def ms720 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 272, 262]
theorem n720 : Done ms720 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok720
def ms721 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 272, 1282]
theorem n721 : Done ms721 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok721
def ms722 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 272]
theorem n722 : Done ms722 := by
  apply Done.branch 1 8 [258, 262, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n719
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n720
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n721
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n721
def ms723 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 274]
theorem n723 : Done ms723 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok723
def ms724 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137, 1296]
theorem n724 : Done ms724 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok724
def ms725 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 137]
theorem n725 : Done ms725 := by
  apply Done.branch 4 8 [272, 274, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n722
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n723
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n724
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n724
def ms726 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 1160, 2304, 2176]
theorem n726 : Done ms726 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok726
def ms727 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 1160, 2304, 2177]
theorem n727 : Done ms727 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok727
def ms728 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 1160, 2304, 2192]
theorem n728 : Done ms728 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok728
def ms729 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 1160, 2304]
theorem n729 : Done ms729 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n726
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n727
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n727
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n728
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n728
def ms730 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 1160, 2305]
theorem n730 : Done ms730 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok730
def ms731 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 1160, 2308]
theorem n731 : Done ms731 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok731
def ms732 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 1160, 2320]
theorem n732 : Done ms732 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok732
def ms733 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776, 1160]
theorem n733 : Done ms733 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n729
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n730
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n730
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n731
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n732
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n732
def ms734 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132, 776]
theorem n734 : Done ms734 := by
  apply Done.branch 3 7 [136, 137, 138, 1160, 2184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n713
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n725
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n725
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n733
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n733
def ms735 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 132]
theorem n735 : Done ms735 := by
  apply Done.branch 3 8 [264, 265, 266, 776, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n649
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n687
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n687
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n734
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n734
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n734
def ms736 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 265, 18, 96, 144]
theorem n736 : Done ms736 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok736
def ms737 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 265, 18, 96, 656]
theorem n737 : Done ms737 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok737
def ms738 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 265, 18, 96]
theorem n738 : Done ms738 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n736
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n737
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n737
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n737
def ms739 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 265, 18, 608]
theorem n739 : Done ms739 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok739
def ms740 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 265, 18]
theorem n740 : Done ms740 := by
  apply Done.branch 5 6 [96, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n738
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n739
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n739
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n739
def ms741 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 265, 146]
theorem n741 : Done ms741 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok741
def ms742 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 265, 530]
theorem n742 : Done ms742 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok742
def ms743 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 265]
theorem n743 : Done ms743 := by
  apply Done.branch 1 4 [18, 146, 274, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n740
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n741
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n741
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n742
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n742
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n742
def ms744 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 266, 80, 160, 260]
theorem n744 : Done ms744 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok744
def ms745 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 266, 80, 160, 772]
theorem n745 : Done ms745 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok745
def ms746 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 266, 80, 160]
theorem n746 : Done ms746 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n744
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n745
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n745
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n745
def ms747 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 266, 80, 672]
theorem n747 : Done ms747 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok747
def ms748 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 266, 80]
theorem n748 : Done ms748 := by
  apply Done.branch 5 7 [160, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n746
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n747
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n747
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n747
def ms749 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 266, 592]
theorem n749 : Done ms749 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok749
def ms750 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 266]
theorem n750 : Done ms750 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n748
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n749
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n749
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n749
def ms751 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 776, 72, 272, 10]
theorem n751 : Done ms751 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok751
def ms752 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 776, 72, 272, 138]
theorem n752 : Done ms752 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok752
def ms753 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 776, 72, 272, 1034]
theorem n753 : Done ms753 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok753
def ms754 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 776, 72, 272]
theorem n754 : Done ms754 := by
  apply Done.branch 1 3 [10, 138, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n751
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n752
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n753
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n753
def ms755 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 776, 72, 274]
theorem n755 : Done ms755 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok755
def ms756 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 776, 72, 1296]
theorem n756 : Done ms756 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok756
def ms757 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 776, 72]
theorem n757 : Done ms757 := by
  apply Done.branch 4 8 [272, 274, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n754
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n755
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n756
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n756
def ms758 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 776, 1096]
theorem n758 : Done ms758 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok758
def ms759 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133, 776]
theorem n759 : Done ms759 := by
  apply Done.branch 3 6 [72, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n757
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n758
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n758
def ms760 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 133]
theorem n760 : Done ms760 := by
  apply Done.branch 3 8 [264, 265, 266, 776, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n687
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n743
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n750
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n759
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n759
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n759
def ms761 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1025, 2050, 68]
theorem n761 : Done ms761 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok761
def ms762 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1025, 2050, 1092]
theorem n762 : Done ms762 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok762
def ms763 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1025, 2050]
theorem n763 : Done ms763 := by
  apply Done.branch 2 6 [68, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n761
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n762
  · exact Done.rename 0xcab9876453201 (by decide +kernel) n762
def ms764 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1025, 2054]
theorem n764 : Done ms764 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok764
def ms765 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1025, 2066]
theorem n765 : Done ms765 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok765
def ms766 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1025, 2178]
theorem n766 : Done ms766 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok766
def ms767 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 67, 644, 776, 1025]
theorem n767 : Done ms767 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n763
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n764
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n764
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n765
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n766
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n766
end EFLPairProof18
