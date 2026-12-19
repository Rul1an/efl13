module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0007
public import EFL13.M33Three.PairProofVijfVrij.Part0010
public import EFL13.M33Three.WordsVijfVrij.Part0006
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms704 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2176]
theorem n704 : Done ms704 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n701
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n703
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n703
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n703
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n703
def ms705 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2178, 2308]
theorem n705 : Done ms705 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok705
def ms706 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088, 2178]
theorem n706 : Done ms706 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9687543210 (by decide +kernel) n703
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n705
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n705
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n705
def ms707 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1088]
theorem n707 : Done ms707 := by
  apply Done.branch 7 11 [2176, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n704
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n706
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n706
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n706
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n706
def ms708 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152, 2112, 1280, 129, 2176]
theorem n708 : Done ms708 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok708
def ms709 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152, 2112, 1280, 129, 2178]
theorem n709 : Done ms709 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok709
def ms710 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152, 2112, 1280, 129, 2180]
theorem n710 : Done ms710 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok710
def ms711 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152, 2112, 1280, 129]
theorem n711 : Done ms711 := by
  apply Done.branch 7 11 [2176, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n708
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n709
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n710
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n710
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n710
def ms712 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152, 2112, 1280, 641]
theorem n712 : Done ms712 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok712
def ms713 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152, 2112, 1280]
theorem n713 : Done ms713 := by
  apply Done.branch 0 7 [129, 641, 4225] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n711
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n712
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n712
def ms714 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152, 2112, 1284]
theorem n714 : Done ms714 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok714
def ms715 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152, 2112]
theorem n715 : Done ms715 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n713
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n714
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n714
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n714
def ms716 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152, 2116]
theorem n716 : Done ms716 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok716
def ms717 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1152]
theorem n717 : Done ms717 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n715
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n716
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n716
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n716
def ms718 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1156, 2306]
theorem n718 : Done ms718 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok718
def ms719 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1156, 2312]
theorem n719 : Done ms719 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok719
def ms720 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090, 1156]
theorem n720 : Done ms720 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9687543210 (by decide +kernel) n705
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n718
  · exact Done.rename 0xcba9867543120 (by decide +kernel) n718
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n719
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n719
def ms721 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640, 1090]
theorem n721 : Done ms721 := by
  apply Done.branch 7 10 [1152, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n717
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n720
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n720
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n720
def ms722 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4640]
theorem n722 : Done ms722 := by
  apply Done.branch 6 10 [1088, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n707
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n721
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n721
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n721
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n721
def ms723 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073]
theorem n723 : Done ms723 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n483
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n644
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n693
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n693
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n693
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n693
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n722
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n722
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n722
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n722
def ms724 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1152, 2304, 4160, 640]
theorem n724 : Done ms724 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok724
def ms725 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1152, 2304, 4160, 641]
theorem n725 : Done ms725 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok725
def ms726 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1152, 2304, 4160]
theorem n726 : Done ms726 := by
  apply Done.branch 7 9 [640, 641, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n724
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n725
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n725
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n725
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n725
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n725
def ms727 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1152, 2304, 4161]
theorem n727 : Done ms727 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok727
def ms728 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1152, 2304]
theorem n728 : Done ms728 := by
  apply Done.branch 6 12 [4160, 4161, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n726
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n727
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n727
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n727
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n727
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n727
def ms729 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1152, 2305, 4352]
theorem n729 : Done ms729 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok729
def ms730 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1152, 2305, 4354]
theorem n730 : Done ms730 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok730
def ms731 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1152, 2305]
theorem n731 : Done ms731 := by
  apply Done.branch 8 12 [4352, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n729
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n730
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n730
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n730
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n730
def ms732 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1152]
theorem n732 : Done ms732 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n728
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n731
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n731
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n731
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n731
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n731
def ms733 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1153, 1280, 2176]
theorem n733 : Done ms733 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok733
def ms734 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1153, 1280, 2178]
theorem n734 : Done ms734 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok734
def ms735 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1153, 1280]
theorem n735 : Done ms735 := by
  apply Done.branch 7 11 [2176, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n733
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n734
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n734
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n734
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n734
def ms736 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1153, 1282]
theorem n736 : Done ms736 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok736
def ms737 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576, 1153]
theorem n737 : Done ms737 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n735
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n736
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n736
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n736
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n736
def ms738 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 576]
theorem n738 : Done ms738 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n732
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n737
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n737
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n737
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n737
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n737
def ms739 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 640, 1088, 768, 2112]
theorem n739 : Done ms739 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok739
def ms740 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 640, 1088, 768, 2114]
theorem n740 : Done ms740 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok740
def ms741 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 640, 1088, 768]
theorem n741 : Done ms741 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n739
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n740
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n740
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n740
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n740
def ms742 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 640, 1088, 770]
theorem n742 : Done ms742 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok742
def ms743 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 640, 1088]
theorem n743 : Done ms743 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n741
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n742
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n742
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n742
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n742
def ms744 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 640, 1090]
theorem n744 : Done ms744 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok744
def ms745 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 640]
theorem n745 : Done ms745 := by
  apply Done.branch 6 10 [1088, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n743
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n744
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n744
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n744
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n744
def ms746 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 642, 1281]
theorem n746 : Done ms746 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok746
def ms747 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 642, 1284]
theorem n747 : Done ms747 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok747
def ms748 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577, 642]
theorem n748 : Done ms748 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbc9a687543210 (by decide +kernel) n736
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n746
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n746
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n747
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n747
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n747
def ms749 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640, 577]
theorem n749 : Done ms749 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n745
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n748
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n748
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n748
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n748
def ms750 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4640]
theorem n750 : Done ms750 := by
  apply Done.branch 6 9 [576, 577, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n738
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n749
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n749
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n749
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n749
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n749
def ms751 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1280, 2176, 4352, 544]
theorem n751 : Done ms751 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok751
def ms752 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1280, 2176, 4352, 545]
theorem n752 : Done ms752 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok752
def ms753 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1280, 2176, 4352]
theorem n753 : Done ms753 := by
  apply Done.branch 5 9 [544, 545, 546, 548, 552, 560] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n751
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n752
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n752
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n752
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n752
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n752
def ms754 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1280, 2176, 4353]
theorem n754 : Done ms754 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok754
def ms755 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1280, 2176]
theorem n755 : Done ms755 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n753
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n754
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n754
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n754
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n754
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n754
def ms756 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1280, 2177]
theorem n756 : Done ms756 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok756
def ms757 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1280]
theorem n757 : Done ms757 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n755
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n756
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n756
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n756
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n756
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n756
def ms758 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1281, 2304, 1152]
theorem n758 : Done ms758 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok758
def ms759 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1281, 2304, 1154]
theorem n759 : Done ms759 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok759
def ms760 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1281, 2304]
theorem n760 : Done ms760 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n758
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n759
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n759
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n759
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n759
def ms761 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1281, 2306]
theorem n761 : Done ms761 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok761
def ms762 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640, 1281]
theorem n762 : Done ms762 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n760
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n761
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n761
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n761
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n761
def ms763 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 640]
theorem n763 : Done ms763 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n757
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n762
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n762
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n762
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n762
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n762
def ms764 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 641, 768, 1152]
theorem n764 : Done ms764 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok764
def ms765 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 641, 768, 1154]
theorem n765 : Done ms765 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok765
def ms766 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 641, 768]
theorem n766 : Done ms766 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n764
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n765
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n765
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n765
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n765
def ms767 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 641, 770]
theorem n767 : Done ms767 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok767
end EFLPairProofVijfVrij
