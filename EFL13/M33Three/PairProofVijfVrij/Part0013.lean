module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0007
public import EFL13.M33Three.PairProofVijfVrij.Part0012
public import EFL13.M33Three.WordsVijfVrij.Part0007
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms832 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072, 4640]
theorem n832 : Done ms832 := by
  apply Done.branch 6 10 [1088, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n825
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n831
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n831
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n831
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n831
def ms833 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3072]
theorem n833 : Done ms833 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n483
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n801
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n801
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n801
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n801
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n832
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n832
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n832
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n832
def ms834 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516, 2056, 528, 1028, 2064]
theorem n834 : Done ms834 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok834
def ms835 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516, 2056, 528, 1028, 2096]
theorem n835 : Done ms835 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok835
def ms836 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516, 2056, 528, 1028]
theorem n836 : Done ms836 := by
  apply Done.branch 4 11 [2064, 2096, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n834
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n835
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n835
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n835
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n835
def ms837 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516, 2056, 528, 1060]
theorem n837 : Done ms837 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok837
def ms838 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516, 2056, 528]
theorem n838 : Done ms838 := by
  apply Done.branch 2 10 [1028, 1060, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n836
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n837
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n837
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n837
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n837
def ms839 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516, 2056, 560]
theorem n839 : Done ms839 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok839
def ms840 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516, 2056]
theorem n840 : Done ms840 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n838
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n839
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n839
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n839
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n839
def ms841 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516, 2088, 2128]
theorem n841 : Done ms841 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok841
def ms842 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516, 2088]
theorem n842 : Done ms842 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xa9cb876524310 (by decide +kernel) n839
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n841
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n841
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n841
def ms843 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 516]
theorem n843 : Done ms843 := by
  apply Done.branch 3 11 [2056, 2088, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n840
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n842
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n842
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n842
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n842
def ms844 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 548, 520, 2052]
theorem n844 : Done ms844 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok844
def ms845 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 548, 520, 2116]
theorem n845 : Done ms845 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok845
def ms846 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 548, 520]
theorem n846 : Done ms846 := by
  apply Done.branch 2 11 [2052, 2116, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n844
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n845
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n845
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n845
def ms847 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 548, 584]
theorem n847 : Done ms847 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok847
def ms848 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610, 548]
theorem n848 : Done ms848 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n846
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n847
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n847
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n847
def ms849 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4610]
theorem n849 : Done ms849 := by
  apply Done.branch 2 9 [516, 548, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n843
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n848
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n848
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n848
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n848
def ms850 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 520, 2064, 528, 1032]
theorem n850 : Done ms850 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok850
def ms851 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 520, 2064, 528, 1064]
theorem n851 : Done ms851 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok851
def ms852 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 520, 2064, 528]
theorem n852 : Done ms852 := by
  apply Done.branch 3 10 [1032, 1064, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n850
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n851
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n851
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n851
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n851
def ms853 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 520, 2064, 560]
theorem n853 : Done ms853 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok853
def ms854 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 520, 2064]
theorem n854 : Done ms854 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n852
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n853
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n853
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n853
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n853
def ms855 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 520, 2096]
theorem n855 : Done ms855 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok855
def ms856 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 520]
theorem n856 : Done ms856 := by
  apply Done.branch 4 11 [2064, 2096, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n854
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n855
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n855
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n855
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n855
def ms857 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 552, 528]
theorem n857 : Done ms857 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok857
def ms858 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 552, 592]
theorem n858 : Done ms858 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok858
def ms859 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612, 552]
theorem n859 : Done ms859 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n857
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n858
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n858
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n858
def ms860 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4612]
theorem n860 : Done ms860 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n856
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n859
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n859
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n859
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n859
def ms861 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640, 516, 520, 4112, 528]
theorem n861 : Done ms861 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok861
def ms862 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640, 516, 520, 4112, 592]
theorem n862 : Done ms862 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok862
def ms863 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640, 516, 520, 4112]
theorem n863 : Done ms863 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n861
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n862
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n862
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n862
def ms864 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640, 516, 520, 4176]
theorem n864 : Done ms864 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok864
def ms865 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640, 516, 520]
theorem n865 : Done ms865 := by
  apply Done.branch 4 12 [4112, 4176, 4240, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n863
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n864
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n864
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n864
def ms866 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640, 516, 584]
theorem n866 : Done ms866 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok866
def ms867 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640, 516]
theorem n867 : Done ms867 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n865
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n866
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n866
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n866
def ms868 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640, 580, 648]
theorem n868 : Done ms868 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok868
def ms869 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640, 580]
theorem n869 : Done ms869 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n866
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n868
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n868
def ms870 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074, 4640]
theorem n870 : Done ms870 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n867
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n869
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n869
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n869
def ms871 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3074]
theorem n871 : Done ms871 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n801
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n849
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n860
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n860
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n860
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n870
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n870
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n870
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n870
def ms872 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088, 4224, 1280, 4160, 1152]
theorem n872 : Done ms872 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok872
def ms873 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088, 4224, 1280, 4160, 1154]
theorem n873 : Done ms873 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok873
def ms874 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088, 4224, 1280, 4160]
theorem n874 : Done ms874 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n872
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n873
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n873
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n873
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n873
def ms875 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088, 4224, 1280, 4162]
theorem n875 : Done ms875 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok875
def ms876 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088, 4224, 1280]
theorem n876 : Done ms876 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n874
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n875
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n875
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n875
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n875
def ms877 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088, 4224, 1282]
theorem n877 : Done ms877 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok877
def ms878 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088, 4224]
theorem n878 : Done ms878 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n876
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n877
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n877
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n877
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n877
def ms879 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088, 4226, 4356]
theorem n879 : Done ms879 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok879
def ms880 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088, 4226]
theorem n880 : Done ms880 := by
  apply Done.branch 8 12 [4352, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xa9cb687543210 (by decide +kernel) n877
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n879
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n879
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n879
def ms881 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1088]
theorem n881 : Done ms881 := by
  apply Done.branch 7 12 [4224, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n878
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n880
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n880
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n880
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n880
def ms882 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1090, 1152, 4160]
theorem n882 : Done ms882 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok882
def ms883 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1090, 1152, 4164]
theorem n883 : Done ms883 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok883
def ms884 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1090, 1152]
theorem n884 : Done ms884 := by
  apply Done.branch 6 12 [4160, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n882
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n883
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n883
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n883
def ms885 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1090, 1156]
theorem n885 : Done ms885 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok885
def ms886 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640, 1090]
theorem n886 : Done ms886 := by
  apply Done.branch 7 10 [1152, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n884
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n885
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n885
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n885
def ms887 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4640]
theorem n887 : Done ms887 := by
  apply Done.branch 6 10 [1088, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n881
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n886
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n886
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n886
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n886
def ms888 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4672, 1152, 4352, 1280]
theorem n888 : Done ms888 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok888
def ms889 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4672, 1152, 4352, 1282]
theorem n889 : Done ms889 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok889
def ms890 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4672, 1152, 4352]
theorem n890 : Done ms890 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n888
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n889
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n889
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n889
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n889
def ms891 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4672, 1152, 4354]
theorem n891 : Done ms891 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok891
def ms892 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4672, 1152]
theorem n892 : Done ms892 := by
  apply Done.branch 8 12 [4352, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n890
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n891
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n891
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n891
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n891
def ms893 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4672, 1154]
theorem n893 : Done ms893 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok893
def ms894 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104, 4672]
theorem n894 : Done ms894 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n892
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n893
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n893
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n893
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n893
def ms895 : List Nat := [31, 480, 1536, 6144, 2560, 5121, 3104]
theorem n895 : Done ms895 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n832
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n870
  · exact Done.rename 0xa9cb876543120 (by decide +kernel) n870
  · exact Done.rename 0xa9cb876541320 (by decide +kernel) n870
  · exact Done.rename 0xa9cb876514320 (by decide +kernel) n870
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n887
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n894
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n894
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n894
end EFLPairProofVijfVrij
