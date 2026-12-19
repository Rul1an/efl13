module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0006
public import EFL13.M33Three.PairProof16.Part0008
public import EFL13.M33Three.PairProof16.Part0009
public import EFL13.M33Three.PairProof16.Part0010
public import EFL13.M33Three.Words16.Part0006
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms704 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1026, 2050, 129]
theorem n704 : Done ms704 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok704
def ms705 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1026, 2050, 145]
theorem n705 : Done ms705 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok705
def ms706 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1026, 2050, 1153]
theorem n706 : Done ms706 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok706
def ms707 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1026, 2050]
theorem n707 : Done ms707 := by
  apply Done.branch 0 7 [129, 145, 161, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n704
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n705
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n705
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n706
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n706
def ms708 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1026, 2054]
theorem n708 : Done ms708 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok708
def ms709 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1026, 2066]
theorem n709 : Done ms709 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok709
def ms710 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1026, 2114]
theorem n710 : Done ms710 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok710
def ms711 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1026]
theorem n711 : Done ms711 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082, 2114, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n707
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n708
  · exact Done.rename 0xcba9678542310 (by decide +kernel) n708
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n709
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n709
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n710
  · exact Done.rename 0xcba9678542310 (by decide +kernel) n710
def ms712 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1030, 1280]
theorem n712 : Done ms712 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok712
def ms713 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1030, 1296]
theorem n713 : Done ms713 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok713
def ms714 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1030]
theorem n714 : Done ms714 := by
  apply Done.branch 8 10 [1280, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n712
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n713
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n713
def ms715 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1042]
theorem n715 : Done ms715 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok715
def ms716 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265, 1090]
theorem n716 : Done ms716 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok716
def ms717 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 265]
theorem n717 : Done ms717 := by
  apply Done.branch 1 10 [1026, 1030, 1034, 1042, 1058, 1090, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n711
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n714
  · exact Done.rename 0xcba9678542310 (by decide +kernel) n714
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n715
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n715
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n716
  · exact Done.rename 0xcba9678542310 (by decide +kernel) n716
def ms718 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769, 74, 132, 264]
theorem n718 : Done ms718 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok718
def ms719 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769, 74, 132, 1288]
theorem n719 : Done ms719 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok719
def ms720 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769, 74, 132]
theorem n720 : Done ms720 := by
  apply Done.branch 3 8 [264, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n718
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n719
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n719
def ms721 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769, 74, 1156]
theorem n721 : Done ms721 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok721
def ms722 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769, 74]
theorem n722 : Done ms722 := by
  apply Done.branch 2 7 [132, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n720
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n721
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n721
def ms723 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769, 1090, 2049]
theorem n723 : Done ms723 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok723
def ms724 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769, 1090, 2057]
theorem n724 : Done ms724 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok724
def ms725 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769, 1090, 2177]
theorem n725 : Done ms725 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok725
def ms726 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769, 1090]
theorem n726 : Done ms726 := by
  apply Done.branch 0 11 [2049, 2057, 2065, 2081, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n723
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n724
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n724
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n724
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n725
def ms727 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 769]
theorem n727 : Done ms727 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n552
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n722
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n722
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n722
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n726
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n726
def ms728 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 1281, 2112, 66, 2057]
theorem n728 : Done ms728 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok728
def ms729 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 1281, 2112, 66, 2177]
theorem n729 : Done ms729 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok729
def ms730 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 1281, 2112, 66]
theorem n730 : Done ms730 := by
  apply Done.branch 0 11 [2049, 2057, 2065, 2081, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a786543201 (by decide +kernel) n566
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n728
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n728
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n728
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n729
def ms731 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 1281, 2112, 74]
theorem n731 : Done ms731 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok731
def ms732 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 1281, 2112, 1090]
theorem n732 : Done ms732 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok732
def ms733 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 1281, 2112]
theorem n733 : Done ms733 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 1090] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n730
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n731
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n731
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n731
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n732
def ms734 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 1281, 2114]
theorem n734 : Done ms734 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok734
def ms735 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 1281, 2120]
theorem n735 : Done ms735 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok735
def ms736 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642, 1281]
theorem n736 : Done ms736 := by
  apply Done.branch 6 11 [2112, 2114, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n733
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n734
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n735
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n735
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n735
def ms737 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69, 642]
theorem n737 : Done ms737 := by
  apply Done.branch 0 8 [257, 265, 273, 289, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n545
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n717
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n717
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n717
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n727
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n736
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n736
def ms738 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 69]
theorem n738 : Done ms738 := by
  apply Done.branch 1 7 [130, 134, 138, 146, 162, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n435
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n635
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n703
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n703
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n703
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n737
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n737
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n737
def ms739 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 66, 129, 1025, 2050]
theorem n739 : Done ms739 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok739
def ms740 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 66, 129, 1025, 2054]
theorem n740 : Done ms740 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok740
def ms741 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 66, 129, 1025]
theorem n741 : Done ms741 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n739
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n740
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n740
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n740
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n740
def ms742 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 66, 129, 1029]
theorem n742 : Done ms742 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok742
def ms743 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 66, 129]
theorem n743 : Done ms743 := by
  apply Done.branch 0 10 [1025, 1029, 1033, 1041, 1057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n741
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n742
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n742
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n742
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n742
def ms744 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 66, 133]
theorem n744 : Done ms744 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok744
def ms745 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 66, 1153]
theorem n745 : Done ms745 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok745
def ms746 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 66]
theorem n746 : Done ms746 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n743
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n744
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n744
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n744
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n744
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n745
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n745
def ms747 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 70, 133]
theorem n747 : Done ms747 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok747
def ms748 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 70, 137]
theorem n748 : Done ms748 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok748
def ms749 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 70, 1153]
theorem n749 : Done ms749 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok749
def ms750 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 70]
theorem n750 : Done ms750 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n744
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n747
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n748
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n748
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n748
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n749
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n749
def ms751 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 1090, 2049]
theorem n751 : Done ms751 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok751
def ms752 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 1090, 2053]
theorem n752 : Done ms752 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok752
def ms753 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 1090, 2177]
theorem n753 : Done ms753 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok753
def ms754 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304, 1090]
theorem n754 : Done ms754 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n751
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n752
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n752
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n752
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n752
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n753
def ms755 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2304]
theorem n755 : Done ms755 := by
  apply Done.branch 1 6 [66, 70, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n746
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n750
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n750
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n750
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n750
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n754
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n754
def ms756 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2305, 1026, 66]
theorem n756 : Done ms756 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok756
def ms757 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2305, 1026, 70]
theorem n757 : Done ms757 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok757
def ms758 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2305, 1026, 2114]
theorem n758 : Done ms758 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok758
def ms759 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2305, 1026]
theorem n759 : Done ms759 := by
  apply Done.branch 1 6 [66, 70, 74, 82, 98, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n756
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n757
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n757
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n757
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n757
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n758
def ms760 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2305, 1030]
theorem n760 : Done ms760 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok760
def ms761 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2305, 1090]
theorem n761 : Done ms761 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok761
def ms762 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2305]
theorem n762 : Done ms762 := by
  apply Done.branch 1 10 [1026, 1030, 1034, 1042, 1058, 1090] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n759
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n760
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n760
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n760
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n760
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n761
def ms763 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2308, 2049, 258, 2050]
theorem n763 : Done ms763 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok763
def ms764 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2308, 2049, 258, 2058]
theorem n764 : Done ms764 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok764
def ms765 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2308, 2049, 258, 2114]
theorem n765 : Done ms765 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok765
def ms766 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2308, 2049, 258]
theorem n766 : Done ms766 := by
  apply Done.branch 1 11 [2050, 2058, 2066, 2082, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n763
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n764
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n764
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n764
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n765
def ms767 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 577, 642, 1280, 2308, 2049, 266]
theorem n767 : Done ms767 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok767
end EFLPairProof16
