module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0008
public import EFL13.M33Three.PairProofVijfVrij.Part0013
public import EFL13.M33Three.WordsVijfVrij.Part0007
public import EFL13.M33Three.WordsVijfVrij.Part0008
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms896 : List Nat := [31, 480, 1536, 6144, 2560, 5121]
theorem n896 : Done ms896 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n833
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n871
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n871
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n871
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n871
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n895
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n895
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n895
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n895
def ms897 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 768, 1152, 2304, 544]
theorem n897 : Done ms897 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok897
def ms898 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 768, 1152, 2304, 545]
theorem n898 : Done ms898 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok898
def ms899 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 768, 1152, 2304]
theorem n899 : Done ms899 := by
  apply Done.branch 5 9 [544, 545, 546, 548, 552, 560] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n897
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n898
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n898
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n898
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n898
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n898
def ms900 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 768, 1152, 2305]
theorem n900 : Done ms900 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok900
def ms901 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 768, 1152]
theorem n901 : Done ms901 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n899
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n900
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n900
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n900
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n900
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n900
def ms902 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 768, 1153, 1280]
theorem n902 : Done ms902 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok902
def ms903 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 768, 1153, 1282]
theorem n903 : Done ms903 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok903
def ms904 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 768, 1153]
theorem n904 : Done ms904 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n902
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n903
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n903
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n903
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n903
def ms905 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 768]
theorem n905 : Done ms905 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n901
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n904
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n904
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n904
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n904
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n904
def ms906 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 769, 1280]
theorem n906 : Done ms906 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok906
def ms907 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 769, 1282]
theorem n907 : Done ms907 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok907
def ms908 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176, 769]
theorem n908 : Done ms908 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n906
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n907
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n907
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n907
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n907
def ms909 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2176]
theorem n909 : Done ms909 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n905
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n908
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n908
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n908
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n908
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n908
def ms910 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2177, 2304, 640]
theorem n910 : Done ms910 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok910
def ms911 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2177, 2304, 642]
theorem n911 : Done ms911 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok911
def ms912 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2177, 2304]
theorem n912 : Done ms912 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n910
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n911
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n911
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n911
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n911
def ms913 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2177, 2306]
theorem n913 : Done ms913 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok913
def ms914 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672, 2177]
theorem n914 : Done ms914 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n912
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n913
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n913
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n913
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n913
def ms915 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072, 4672]
theorem n915 : Done ms915 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n909
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n914
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n914
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n914
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n914
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n914
def ms916 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3072]
theorem n916 : Done ms916 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n544
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n832
  · exact Done.rename 0xcb9a876543201 (by decide +kernel) n832
  · exact Done.rename 0xcb9a876543021 (by decide +kernel) n832
  · exact Done.rename 0xcb9a876540321 (by decide +kernel) n832
  · exact Done.rename 0xcb9a876504321 (by decide +kernel) n832
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n915
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n915
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n915
def ms917 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576, 2176, 768, 1088, 2304]
theorem n917 : Done ms917 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok917
def ms918 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576, 2176, 768, 1088, 2306]
theorem n918 : Done ms918 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok918
def ms919 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576, 2176, 768, 1088]
theorem n919 : Done ms919 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n917
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n918
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n918
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n918
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n918
def ms920 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576, 2176, 768, 1090]
theorem n920 : Done ms920 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok920
def ms921 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576, 2176, 768]
theorem n921 : Done ms921 := by
  apply Done.branch 6 10 [1088, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n919
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n920
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n920
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n920
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n920
def ms922 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576, 2176, 770]
theorem n922 : Done ms922 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok922
def ms923 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576, 2176]
theorem n923 : Done ms923 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n921
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n922
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n922
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n922
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n922
def ms924 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576, 2178, 2308]
theorem n924 : Done ms924 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok924
def ms925 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576, 2178]
theorem n925 : Done ms925 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xa9cb687543210 (by decide +kernel) n922
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n924
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n924
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n924
def ms926 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 576]
theorem n926 : Done ms926 := by
  apply Done.branch 7 11 [2176, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n923
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n925
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n925
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n925
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n925
def ms927 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 578, 640, 2112]
theorem n927 : Done ms927 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok927
def ms928 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 578, 640, 2116]
theorem n928 : Done ms928 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok928
def ms929 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 578, 640]
theorem n929 : Done ms929 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n927
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n928
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n928
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n928
def ms930 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 578, 644]
theorem n930 : Done ms930 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok930
def ms931 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609, 578]
theorem n931 : Done ms931 := by
  apply Done.branch 7 9 [640, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n929
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n930
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n930
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n930
def ms932 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4609]
theorem n932 : Done ms932 := by
  apply Done.branch 6 9 [576, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n926
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n931
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n931
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n931
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n931
def ms933 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028, 4104, 1040, 4100, 1032]
theorem n933 : Done ms933 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok933
def ms934 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028, 4104, 1040, 4100, 1096]
theorem n934 : Done ms934 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok934
def ms935 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028, 4104, 1040, 4100]
theorem n935 : Done ms935 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n933
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n934
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n934
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n934
def ms936 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028, 4104, 1040, 4164]
theorem n936 : Done ms936 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok936
def ms937 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028, 4104, 1040]
theorem n937 : Done ms937 := by
  apply Done.branch 2 12 [4100, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n935
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n936
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n936
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n936
def ms938 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028, 4104, 1104]
theorem n938 : Done ms938 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok938
def ms939 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028, 4104]
theorem n939 : Done ms939 := by
  apply Done.branch 4 10 [1040, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n937
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n938
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n938
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n938
def ms940 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028, 4168, 4240]
theorem n940 : Done ms940 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok940
def ms941 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028, 4168]
theorem n941 : Done ms941 := by
  apply Done.branch 4 12 [4112, 4240, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xa9cb876524301 (by decide +kernel) n938
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n940
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n940
def ms942 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1028]
theorem n942 : Done ms942 := by
  apply Done.branch 3 12 [4104, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n939
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n941
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n941
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n941
def ms943 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1092, 1032]
theorem n943 : Done ms943 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok943
def ms944 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1092, 1160]
theorem n944 : Done ms944 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok944
def ms945 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610, 1092]
theorem n945 : Done ms945 := by
  apply Done.branch 3 10 [1032, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n943
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n944
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n944
def ms946 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4610]
theorem n946 : Done ms946 := by
  apply Done.branch 2 10 [1028, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n942
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n945
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n945
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n945
def ms947 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4672, 2176, 1280, 2304]
theorem n947 : Done ms947 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok947
def ms948 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4672, 2176, 1280, 2306]
theorem n948 : Done ms948 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok948
def ms949 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4672, 2176, 1280]
theorem n949 : Done ms949 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n947
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n948
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n948
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n948
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n948
def ms950 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4672, 2176, 1282]
theorem n950 : Done ms950 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok950
def ms951 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4672, 2176]
theorem n951 : Done ms951 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n949
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n950
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n950
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n950
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n950
def ms952 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4672, 2178]
theorem n952 : Done ms952 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok952
def ms953 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073, 4672]
theorem n953 : Done ms953 := by
  apply Done.branch 7 11 [2176, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n951
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n952
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n952
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n952
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n952
def ms954 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3073]
theorem n954 : Done ms954 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9acb876543210 (by decide +kernel) n832
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n932
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n946
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n946
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n946
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n946
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n953
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n953
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n953
def ms955 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4672, 640, 2304]
theorem n955 : Done ms955 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok955
def ms956 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4672, 640, 2305]
theorem n956 : Done ms956 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok956
def ms957 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4672, 640]
theorem n957 : Done ms957 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n955
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n956
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n956
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n956
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n956
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n956
def ms958 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4672, 641]
theorem n958 : Done ms958 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok958
def ms959 : List Nat := [31, 480, 1536, 6144, 2560, 5152, 3136, 4672]
theorem n959 : Done ms959 := by
  apply Done.branch 7 9 [640, 641, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n957
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n958
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n958
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n958
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n958
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n958
end EFLPairProofVijfVrij
