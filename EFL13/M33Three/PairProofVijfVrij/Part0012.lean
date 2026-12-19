module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0008
public import EFL13.M33Three.PairProofVijfVrij.Part0011
public import EFL13.M33Three.WordsVijfVrij.Part0006
public import EFL13.M33Three.WordsVijfVrij.Part0007
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms768 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672, 641]
theorem n768 : Done ms768 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n766
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n767
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n767
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n767
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n767
def ms769 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104, 4672]
theorem n769 : Done ms769 := by
  apply Done.branch 7 9 [640, 641, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n763
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n768
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n768
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n768
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n768
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n768
def ms770 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3104]
theorem n770 : Done ms770 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n544
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n722
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n722
  · exact Done.rename 0xbc9a876543021 (by decide +kernel) n722
  · exact Done.rename 0xbc9a876540321 (by decide +kernel) n722
  · exact Done.rename 0xbc9a876504321 (by decide +kernel) n722
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n750
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n769
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n769
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n769
def ms771 : List Nat := [31, 480, 1536, 6144, 2560, 5120]
theorem n771 : Done ms771 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n545
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n723
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n723
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n723
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n723
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n723
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n770
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n770
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n770
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n770
def ms772 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1040, 2056, 516, 2064, 1026]
theorem n772 : Done ms772 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok772
def ms773 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1040, 2056, 516, 2064, 1058]
theorem n773 : Done ms773 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok773
def ms774 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1040, 2056, 516, 2064]
theorem n774 : Done ms774 := by
  apply Done.branch 1 10 [1026, 1058, 1090, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n772
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n773
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n773
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n773
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n773
def ms775 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1040, 2056, 516, 2096]
theorem n775 : Done ms775 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok775
def ms776 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1040, 2056, 516]
theorem n776 : Done ms776 := by
  apply Done.branch 4 11 [2064, 2096, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n774
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n775
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n775
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n775
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n775
def ms777 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1040, 2056, 548]
theorem n777 : Done ms777 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok777
def ms778 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1040, 2056]
theorem n778 : Done ms778 := by
  apply Done.branch 2 9 [516, 548, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n776
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n777
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n777
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n777
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n777
def ms779 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1040, 2088]
theorem n779 : Done ms779 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok779
def ms780 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1040]
theorem n780 : Done ms780 := by
  apply Done.branch 3 11 [2056, 2088, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n778
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n779
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n779
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n779
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n779
def ms781 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1072, 2064, 1092]
theorem n781 : Done ms781 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok781
def ms782 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1072, 2064]
theorem n782 : Done ms782 := by
  apply Done.branch 2 10 [1028, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a876524301 (by decide +kernel) n777
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n781
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n781
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n781
def ms783 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1072, 2128]
theorem n783 : Done ms783 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok783
def ms784 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520, 1072]
theorem n784 : Done ms784 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n782
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n783
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n783
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n783
def ms785 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 520]
theorem n785 : Done ms785 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n780
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n784
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n784
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n784
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n784
def ms786 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 552, 528, 1032, 2056]
theorem n786 : Done ms786 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok786
def ms787 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 552, 528, 1032, 2120]
theorem n787 : Done ms787 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok787
def ms788 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 552, 528, 1032]
theorem n788 : Done ms788 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n786
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n787
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n787
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n787
def ms789 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 552, 528, 1096]
theorem n789 : Done ms789 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok789
def ms790 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 552, 528]
theorem n790 : Done ms790 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n788
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n789
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n789
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n789
def ms791 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 552, 592]
theorem n791 : Done ms791 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok791
def ms792 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052, 552]
theorem n792 : Done ms792 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n790
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n791
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n791
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n791
def ms793 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2052]
theorem n793 : Done ms793 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n785
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n792
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n792
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n792
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n792
def ms794 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2084, 2056, 516, 2064]
theorem n794 : Done ms794 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok794
def ms795 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2084, 2056, 516, 2128]
theorem n795 : Done ms795 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok795
def ms796 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2084, 2056, 516]
theorem n796 : Done ms796 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n794
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n795
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n795
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n795
def ms797 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2084, 2056, 580]
theorem n797 : Done ms797 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok797
def ms798 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2084, 2056]
theorem n798 : Done ms798 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n796
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n797
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n797
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n797
def ms799 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2084, 2120]
theorem n799 : Done ms799 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok799
def ms800 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610, 2084]
theorem n800 : Done ms800 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n798
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n799
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n799
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n799
def ms801 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4610]
theorem n801 : Done ms801 := by
  apply Done.branch 2 11 [2052, 2084, 2116, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n793
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n800
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n800
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n800
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n800
def ms802 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1280, 4160, 2176]
theorem n802 : Done ms802 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok802
def ms803 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1280, 4160, 2177]
theorem n803 : Done ms803 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok803
def ms804 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1280, 4160, 2178]
theorem n804 : Done ms804 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok804
def ms805 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1280, 4160]
theorem n805 : Done ms805 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n802
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n803
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n804
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n804
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n804
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n804
def ms806 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1280, 4162, 4224]
theorem n806 : Done ms806 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok806
def ms807 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1280, 4162, 4228]
theorem n807 : Done ms807 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok807
def ms808 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1280, 4162]
theorem n808 : Done ms808 := by
  apply Done.branch 7 12 [4224, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n806
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n807
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n807
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n807
def ms809 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1280]
theorem n809 : Done ms809 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n805
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n808
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n808
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n808
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n808
def ms810 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1282, 514, 2304]
theorem n810 : Done ms810 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok810
def ms811 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1282, 514, 2305]
theorem n811 : Done ms811 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok811
def ms812 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1282, 514, 2308]
theorem n812 : Done ms812 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok812
def ms813 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1282, 514]
theorem n813 : Done ms813 := by
  apply Done.branch 8 11 [2304, 2305, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n810
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n811
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n812
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n812
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n812
def ms814 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1282, 578]
theorem n814 : Done ms814 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok814
def ms815 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352, 1282]
theorem n815 : Done ms815 := by
  apply Done.branch 1 9 [514, 578, 642] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n813
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n814
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n814
def ms816 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4352]
theorem n816 : Done ms816 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n809
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n815
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n815
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n815
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n815
def ms817 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4354, 1280, 4164]
theorem n817 : Done ms817 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok817
def ms818 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4354, 1280]
theorem n818 : Done ms818 := by
  apply Done.branch 6 12 [4160, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n808
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n817
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n817
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n817
def ms819 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4354, 1284]
theorem n819 : Done ms819 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok819
def ms820 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152, 4354]
theorem n820 : Done ms820 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n818
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n819
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n819
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n819
def ms821 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1152]
theorem n821 : Done ms821 := by
  apply Done.branch 8 12 [4352, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n816
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n820
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n820
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n820
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n820
def ms822 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1154, 1280]
theorem n822 : Done ms822 := by
  apply Done.branch 7 12 [4224, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n815
  · exact Done.rename 0xcba9786543120 (by decide +kernel) n819
  · exact Done.rename 0xcba9786541320 (by decide +kernel) n819
  · exact Done.rename 0xcba9786514320 (by decide +kernel) n819
def ms823 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1154, 1284]
theorem n823 : Done ms823 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok823
def ms824 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088, 1154]
theorem n824 : Done ms824 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n822
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n823
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n823
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n823
def ms825 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1088]
theorem n825 : Done ms825 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n821
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n824
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n824
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n824
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n824
def ms826 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1090, 1156, 2304]
theorem n826 : Done ms826 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok826
def ms827 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1090, 1156, 2305]
theorem n827 : Done ms827 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok827
def ms828 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1090, 1156, 2306]
theorem n828 : Done ms828 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok828
def ms829 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1090, 1156, 2312]
theorem n829 : Done ms829 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok829
def ms830 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1090, 1156]
theorem n830 : Done ms830 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n826
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n827
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n828
  · exact Done.rename 0xcba9867543120 (by decide +kernel) n828
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n829
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n829
def ms831 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640, 1090]
theorem n831 : Done ms831 := by
  apply Done.branch 7 10 [1152, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n824
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n830
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n830
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n830
end EFLPairProofVijfVrij
