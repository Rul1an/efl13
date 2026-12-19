module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0011
public import EFL13.M33Three.PairProofVijfVrij.Part0012
public import EFL13.M33Three.PairProofVijfVrij.Part0013
public import EFL13.M33Three.PairProofVijfVrij.Part0014
public import EFL13.M33Three.PairProofVijfVrij.Part0015
public import EFL13.M33Three.WordsVijfVrij.Part0008
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1024 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3104, 4672]
theorem n1024 : Done ms1024 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180, 4228] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1022
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1023
  · exact Done.rename 0xbc9a875643201 (by decide +kernel) n1023
  · exact Done.rename 0xa9cb875643210 (by decide +kernel) n1023
  · exact Done.rename 0x9abc876543201 (by decide +kernel) n1023
def ms1025 : List Nat := [31, 480, 1536, 6144, 2561, 5122, 3104]
theorem n1025 : Done ms1025 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9acb876543210 (by decide +kernel) n946
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n1015
  · exact Done.rename 0xa9cb876542310 (by decide +kernel) n1015
  · exact Done.rename 0xa9cb876524310 (by decide +kernel) n1015
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1021
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1024
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1024
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1024
def ms1026 : List Nat := [31, 480, 1536, 6144, 2561, 5122]
theorem n1026 : Done ms1026 := by
  apply Done.branch 10 11 [3072, 3076, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1009
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1016
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1016
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1016
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1025
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1025
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1025
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1025
def ms1027 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3072]
theorem n1027 : Done ms1027 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n722
  · exact Done.rename 0xcb9a876543201 (by decide +kernel) n870
  · exact Done.rename 0xcb9a876543021 (by decide +kernel) n870
  · exact Done.rename 0xcb9a876540321 (by decide +kernel) n870
  · exact Done.rename 0xcb9a876504321 (by decide +kernel) n870
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n953
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n953
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n953
def ms1028 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3074, 4672, 2176]
theorem n1028 : Done ms1028 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1028
def ms1029 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3074, 4672, 2180]
theorem n1029 : Done ms1029 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1029
def ms1030 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3074, 4672]
theorem n1030 : Done ms1030 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1028
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1029
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1029
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1029
def ms1031 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3074]
theorem n1031 : Done ms1031 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9acb876543201 (by decide +kernel) n870
  · exact Done.rename 0xcb9a876543201 (by decide +kernel) n991
  · exact Done.rename 0xcb9a876543102 (by decide +kernel) n1015
  · exact Done.rename 0xcb9a876541302 (by decide +kernel) n1015
  · exact Done.rename 0xcb9a876514302 (by decide +kernel) n1015
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1030
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1030
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1030
def ms1032 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3136, 4672, 640]
theorem n1032 : Done ms1032 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1032
def ms1033 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3136, 4672, 642]
theorem n1033 : Done ms1033 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1033
def ms1034 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3136, 4672]
theorem n1034 : Done ms1034 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1032
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1033
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1033
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1033
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1033
def ms1035 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3136, 4736]
theorem n1035 : Done ms1035 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1035
def ms1036 : List Nat := [31, 480, 1536, 6144, 2561, 5152, 3136]
theorem n1036 : Done ms1036 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9acb875643210 (by decide +kernel) n953
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n1030
  · exact Done.rename 0xa9cb876543120 (by decide +kernel) n1030
  · exact Done.rename 0xa9cb876541320 (by decide +kernel) n1030
  · exact Done.rename 0xa9cb876514320 (by decide +kernel) n1030
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1034
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1035
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1035
def ms1037 : List Nat := [31, 480, 1536, 6144, 2561, 5152]
theorem n1037 : Done ms1037 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1027
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1031
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1031
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1031
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1031
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1036
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1036
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1036
def ms1038 : List Nat := [31, 480, 1536, 6144, 2561]
theorem n1038 : Done ms1038 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n896
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1008
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1026
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1026
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1026
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1026
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1037
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1037
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1037
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1037
def ms1039 : List Nat := [31, 480, 1536, 6144, 2592, 5152, 3072]
theorem n1039 : Done ms1039 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n750
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n887
  · exact Done.rename 0xcb9a876543201 (by decide +kernel) n887
  · exact Done.rename 0xcb9a876543021 (by decide +kernel) n887
  · exact Done.rename 0xcb9a876540321 (by decide +kernel) n887
  · exact Done.rename 0xcb9a876504321 (by decide +kernel) n887
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n959
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n959
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n959
def ms1040 : List Nat := [31, 480, 1536, 6144, 2592, 5152, 3073]
theorem n1040 : Done ms1040 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n887
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1001
  · exact Done.rename 0xbca9876543201 (by decide +kernel) n1021
  · exact Done.rename 0xbca9876543021 (by decide +kernel) n1021
  · exact Done.rename 0xbca9876540321 (by decide +kernel) n1021
  · exact Done.rename 0xbca9876504321 (by decide +kernel) n1021
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n1034
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1034
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1034
def ms1041 : List Nat := [31, 480, 1536, 6144, 2592, 5152, 3136, 4672, 640]
theorem n1041 : Done ms1041 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1041
def ms1042 : List Nat := [31, 480, 1536, 6144, 2592, 5152, 3136, 4672, 641]
theorem n1042 : Done ms1042 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1042
def ms1043 : List Nat := [31, 480, 1536, 6144, 2592, 5152, 3136, 4672]
theorem n1043 : Done ms1043 := by
  apply Done.branch 7 9 [640, 641, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1041
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1042
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1042
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1042
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1042
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1042
def ms1044 : List Nat := [31, 480, 1536, 6144, 2592, 5152, 3136, 4736]
theorem n1044 : Done ms1044 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1044
def ms1045 : List Nat := [31, 480, 1536, 6144, 2592, 5152, 3136]
theorem n1045 : Done ms1045 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n959
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n1034
  · exact Done.rename 0xbca9875643201 (by decide +kernel) n1034
  · exact Done.rename 0xbca9875643021 (by decide +kernel) n1034
  · exact Done.rename 0xbca9875640321 (by decide +kernel) n1034
  · exact Done.rename 0xbca9875604321 (by decide +kernel) n1034
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1043
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1044
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1044
def ms1046 : List Nat := [31, 480, 1536, 6144, 2592, 5152]
theorem n1046 : Done ms1046 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1039
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1040
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1040
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1040
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1040
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1040
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1045
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1045
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1045
def ms1047 : List Nat := [31, 480, 1536, 6144, 2592, 5184, 3072]
theorem n1047 : Done ms1047 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n769
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n894
  · exact Done.rename 0xcb9a876543201 (by decide +kernel) n894
  · exact Done.rename 0xcb9a876543021 (by decide +kernel) n894
  · exact Done.rename 0xcb9a876540321 (by decide +kernel) n894
  · exact Done.rename 0xcb9a876504321 (by decide +kernel) n894
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n964
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n964
def ms1048 : List Nat := [31, 480, 1536, 6144, 2592, 5184, 3073]
theorem n1048 : Done ms1048 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9acb876543210 (by decide +kernel) n894
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n1006
  · exact Done.rename 0xbca9875643201 (by decide +kernel) n1024
  · exact Done.rename 0xbca9875643021 (by decide +kernel) n1024
  · exact Done.rename 0xbca9875640321 (by decide +kernel) n1024
  · exact Done.rename 0xbca9875604321 (by decide +kernel) n1024
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1035
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1035
def ms1049 : List Nat := [31, 480, 1536, 6144, 2592, 5184, 3200, 4864]
theorem n1049 : Done ms1049 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1049
def ms1050 : List Nat := [31, 480, 1536, 6144, 2592, 5184, 3200]
theorem n1050 : Done ms1050 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9acb857643210 (by decide +kernel) n964
  · exact Done.rename 0x9acb857643210 (by decide +kernel) n1035
  · exact Done.rename 0x9acb857643201 (by decide +kernel) n1035
  · exact Done.rename 0x9acb857643021 (by decide +kernel) n1035
  · exact Done.rename 0x9acb857640321 (by decide +kernel) n1035
  · exact Done.rename 0x9acb857604321 (by decide +kernel) n1035
  · exact Done.rename 0xbca9856743210 (by decide +kernel) n1044
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1049
def ms1051 : List Nat := [31, 480, 1536, 6144, 2592, 5184]
theorem n1051 : Done ms1051 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1047
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1048
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1048
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1048
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1048
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1048
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1050
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1050
def ms1052 : List Nat := [31, 480, 1536, 6144, 2592]
theorem n1052 : Done ms1052 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n966
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1037
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n1037
  · exact Done.rename 0xbc9a876543021 (by decide +kernel) n1037
  · exact Done.rename 0xbc9a876540321 (by decide +kernel) n1037
  · exact Done.rename 0xbc9a876504321 (by decide +kernel) n1037
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1046
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1051
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1051
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1051
def ms1053 : List Nat := [31, 480, 1536, 6144]
theorem n1053 : Done ms1053 := by
  apply Done.branch 9 11 [2560, 2561, 2562, 2564, 2568, 2576, 2592, 2624, 2688, 2816] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n967
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1038
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1038
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1038
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1038
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1038
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1052
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1052
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1052
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1052
def ms1054 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 520, 1040, 2056, 528]
theorem n1054 : Done ms1054 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1054
def ms1055 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 520, 1040, 2056, 560]
theorem n1055 : Done ms1055 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1055
def ms1056 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 520, 1040, 2056]
theorem n1056 : Done ms1056 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1054
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1055
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1055
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1055
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1055
def ms1057 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 520, 1040, 2088]
theorem n1057 : Done ms1057 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1057
def ms1058 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 520, 1040]
theorem n1058 : Done ms1058 := by
  apply Done.branch 3 11 [2056, 2088, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1056
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1057
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1057
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1057
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1057
def ms1059 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 520, 1072]
theorem n1059 : Done ms1059 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1059
def ms1060 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 520]
theorem n1060 : Done ms1060 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1058
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1059
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1059
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1059
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1059
def ms1061 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 552, 528, 1032]
theorem n1061 : Done ms1061 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1061
def ms1062 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 552, 528, 1096]
theorem n1062 : Done ms1062 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1062
def ms1063 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 552, 528]
theorem n1063 : Done ms1063 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1061
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1062
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1062
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1062
def ms1064 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 552, 592]
theorem n1064 : Done ms1064 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1064
def ms1065 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612, 552]
theorem n1065 : Done ms1065 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1063
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1064
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1064
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1064
def ms1066 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4612]
theorem n1066 : Done ms1066 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1060
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1065
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1065
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1065
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1065
def ms1067 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 520, 528, 4100, 4104, 36]
theorem n1067 : Done ms1067 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1067
def ms1068 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 520, 528, 4100, 4104, 1060]
theorem n1068 : Done ms1068 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1068
def ms1069 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 520, 528, 4100, 4104]
theorem n1069 : Done ms1069 := by
  apply Done.branch 2 5 [36, 1060, 2084] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1067
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1068
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1068
def ms1070 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 520, 528, 4100, 4168]
theorem n1070 : Done ms1070 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1070
def ms1071 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 520, 528, 4100]
theorem n1071 : Done ms1071 := by
  apply Done.branch 3 12 [4104, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1069
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1070
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1070
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1070
def ms1072 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 520, 528, 4164]
theorem n1072 : Done ms1072 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1072
def ms1073 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 520, 528]
theorem n1073 : Done ms1073 := by
  apply Done.branch 2 12 [4100, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1071
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1072
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1072
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1072
def ms1074 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 520, 592]
theorem n1074 : Done ms1074 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1074
def ms1075 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 520]
theorem n1075 : Done ms1075 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1073
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1074
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1074
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1074
def ms1076 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 584, 36]
theorem n1076 : Done ms1076 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1076
def ms1077 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 584, 1060]
theorem n1077 : Done ms1077 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1077
def ms1078 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516, 584]
theorem n1078 : Done ms1078 := by
  apply Done.branch 2 5 [36, 1060, 2084] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1076
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1077
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1077
def ms1079 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 516]
theorem n1079 : Done ms1079 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1075
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1078
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1078
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1078
def ms1080 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 580, 40, 648]
theorem n1080 : Done ms1080 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1080
def ms1081 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 580, 40]
theorem n1081 : Done ms1081 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1076
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1080
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1080
def ms1082 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 580, 1064]
theorem n1082 : Done ms1082 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1082
def ms1083 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640, 580]
theorem n1083 : Done ms1083 := by
  apply Done.branch 3 5 [40, 1064, 2088] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1081
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1082
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1082
def ms1084 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072, 4640]
theorem n1084 : Done ms1084 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1079
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1083
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1083
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1083
def ms1085 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3072]
theorem n1085 : Done ms1085 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n801
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1066
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1066
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1066
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1084
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1084
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1084
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1084
def ms1086 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608, 520, 528, 1032, 2064]
theorem n1086 : Done ms1086 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1086
def ms1087 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608, 520, 528, 1032, 2096]
theorem n1087 : Done ms1087 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1087
end EFLPairProofVijfVrij
