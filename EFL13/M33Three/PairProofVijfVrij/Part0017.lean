module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0016
public import EFL13.M33Three.WordsVijfVrij.Part0008
public import EFL13.M33Three.WordsVijfVrij.Part0009
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1088 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608, 520, 528, 1032]
theorem n1088 : Done ms1088 := by
  apply Done.branch 4 11 [2064, 2096, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1086
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1087
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1087
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1087
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1087
def ms1089 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608, 520, 528, 1064]
theorem n1089 : Done ms1089 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1089
def ms1090 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608, 520, 528]
theorem n1090 : Done ms1090 := by
  apply Done.branch 3 10 [1032, 1064, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1088
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1089
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1089
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1089
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1089
def ms1091 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608, 520, 560]
theorem n1091 : Done ms1091 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1091
def ms1092 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608, 520]
theorem n1092 : Done ms1092 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1090
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1091
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1091
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1091
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1091
def ms1093 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608, 552, 592]
theorem n1093 : Done ms1093 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1093
def ms1094 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608, 552]
theorem n1094 : Done ms1094 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1091
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1093
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1093
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1093
def ms1095 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4608]
theorem n1095 : Done ms1095 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1092
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1094
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1094
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1094
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1094
def ms1096 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4612, 520, 528, 1032]
theorem n1096 : Done ms1096 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1096
def ms1097 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4612, 520, 528, 1064]
theorem n1097 : Done ms1097 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1097
def ms1098 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4612, 520, 528]
theorem n1098 : Done ms1098 := by
  apply Done.branch 3 10 [1032, 1064, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1096
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1097
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1097
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1097
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1097
def ms1099 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4612, 520, 560]
theorem n1099 : Done ms1099 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1099
def ms1100 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4612, 520]
theorem n1100 : Done ms1100 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1098
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1099
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1099
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1099
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1099
def ms1101 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4612, 552]
theorem n1101 : Done ms1101 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1101
def ms1102 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4612]
theorem n1102 : Done ms1102 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1100
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1101
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1101
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1101
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1101
def ms1103 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4616, 528, 1040]
theorem n1103 : Done ms1103 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1103
def ms1104 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4616, 528, 1072]
theorem n1104 : Done ms1104 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1104
def ms1105 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4616, 528]
theorem n1105 : Done ms1105 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1103
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1104
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1104
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1104
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1104
def ms1106 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4616, 560]
theorem n1106 : Done ms1106 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1106
def ms1107 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4616]
theorem n1107 : Done ms1107 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1105
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1106
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1106
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1106
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1106
def ms1108 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4640, 520, 528]
theorem n1108 : Done ms1108 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1108
def ms1109 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4640, 520, 592]
theorem n1109 : Done ms1109 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1109
def ms1110 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4640, 520]
theorem n1110 : Done ms1110 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1108
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1109
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1109
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1109
def ms1111 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4640, 584]
theorem n1111 : Done ms1111 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1111
def ms1112 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076, 4640]
theorem n1112 : Done ms1112 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1110
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1111
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1111
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1111
def ms1113 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3076]
theorem n1113 : Done ms1113 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1095
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1102
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1107
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1107
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1112
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1112
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1112
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1112
def ms1114 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 576, 4224, 4352, 640]
theorem n1114 : Done ms1114 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1114
def ms1115 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 576, 4224, 4352, 641]
theorem n1115 : Done ms1115 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1115
def ms1116 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 576, 4224, 4352, 644]
theorem n1116 : Done ms1116 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1116
def ms1117 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 576, 4224, 4352]
theorem n1117 : Done ms1117 := by
  apply Done.branch 7 9 [640, 641, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1114
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1115
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1115
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1116
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1116
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1116
def ms1118 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 576, 4224, 4356]
theorem n1118 : Done ms1118 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1118
def ms1119 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 576, 4224]
theorem n1119 : Done ms1119 := by
  apply Done.branch 8 12 [4352, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1117
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1118
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1118
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1118
def ms1120 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 576, 4228]
theorem n1120 : Done ms1120 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1120
def ms1121 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 576]
theorem n1121 : Done ms1121 := by
  apply Done.branch 7 12 [4224, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1119
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1120
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1120
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1120
def ms1122 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 577, 4224, 4352, 1088]
theorem n1122 : Done ms1122 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1122
def ms1123 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 577, 4224, 4352, 1092]
theorem n1123 : Done ms1123 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1123
def ms1124 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 577, 4224, 4352]
theorem n1124 : Done ms1124 := by
  apply Done.branch 6 10 [1088, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1122
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1123
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1123
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1123
def ms1125 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 577, 4224, 4356]
theorem n1125 : Done ms1125 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1125
def ms1126 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 577, 4224]
theorem n1126 : Done ms1126 := by
  apply Done.branch 8 12 [4352, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1124
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1125
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1125
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1125
def ms1127 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 577, 4228]
theorem n1127 : Done ms1127 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1127
def ms1128 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 577]
theorem n1128 : Done ms1128 := by
  apply Done.branch 7 12 [4224, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1126
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1127
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1127
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1127
def ms1129 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 580, 1028]
theorem n1129 : Done ms1129 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1129
def ms1130 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 580, 1156]
theorem n1130 : Done ms1130 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1130
def ms1131 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608, 580]
theorem n1131 : Done ms1131 := by
  apply Done.branch 2 10 [1028, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1129
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1130
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1130
def ms1132 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4608]
theorem n1132 : Done ms1132 := by
  apply Done.branch 6 9 [576, 577, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1121
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1128
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1128
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1131
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1131
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1131
def ms1133 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4612, 1032, 2064]
theorem n1133 : Done ms1133 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1133
def ms1134 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4612, 1032, 2128]
theorem n1134 : Done ms1134 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1134
def ms1135 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4612, 1032]
theorem n1135 : Done ms1135 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1133
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1134
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1134
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1134
def ms1136 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4612, 1096]
theorem n1136 : Done ms1136 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1136
def ms1137 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4612]
theorem n1137 : Done ms1137 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1135
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1136
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1136
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1136
def ms1138 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4640, 516, 520, 1040]
theorem n1138 : Done ms1138 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1138
def ms1139 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4640, 516, 520, 1104]
theorem n1139 : Done ms1139 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1139
def ms1140 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4640, 516, 520]
theorem n1140 : Done ms1140 := by
  apply Done.branch 4 10 [1040, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1138
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1139
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1139
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1139
def ms1141 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4640, 516, 584]
theorem n1141 : Done ms1141 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1141
def ms1142 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4640, 516]
theorem n1142 : Done ms1142 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1140
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1141
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1141
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1141
def ms1143 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4640, 580]
theorem n1143 : Done ms1143 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1143
def ms1144 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4640]
theorem n1144 : Done ms1144 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1142
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1143
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1143
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1143
def ms1145 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4672, 4224, 768]
theorem n1145 : Done ms1145 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1145
def ms1146 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4672, 4224, 769]
theorem n1146 : Done ms1146 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1146
def ms1147 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4672, 4224, 772]
theorem n1147 : Done ms1147 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1147
def ms1148 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4672, 4224]
theorem n1148 : Done ms1148 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1145
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1146
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1146
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1147
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1147
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1147
def ms1149 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4672, 4228]
theorem n1149 : Done ms1149 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1149
def ms1150 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104, 4672]
theorem n1150 : Done ms1150 := by
  apply Done.branch 7 12 [4224, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1148
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1149
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1149
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1149
def ms1151 : List Nat := [31, 480, 1536, 6145, 2560, 5122, 3104]
theorem n1151 : Done ms1151 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1132
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1137
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1137
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1137
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1144
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1150
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1150
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1150
end EFLPairProofVijfVrij
