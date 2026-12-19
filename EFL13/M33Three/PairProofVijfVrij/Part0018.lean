module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0013
public import EFL13.M33Three.PairProofVijfVrij.Part0014
public import EFL13.M33Three.PairProofVijfVrij.Part0016
public import EFL13.M33Three.PairProofVijfVrij.Part0017
public import EFL13.M33Three.WordsVijfVrij.Part0009
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1152 : List Nat := [31, 480, 1536, 6145, 2560, 5122]
theorem n1152 : Done ms1152 := by
  apply Done.branch 10 11 [3072, 3076, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1085
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1113
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1113
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1113
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1151
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1151
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1151
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1151
def ms1153 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672, 2176, 2304, 4224, 2080]
theorem n1153 : Done ms1153 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1153
def ms1154 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672, 2176, 2304, 4224, 2082]
theorem n1154 : Done ms1154 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1154
def ms1155 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672, 2176, 2304, 4224]
theorem n1155 : Done ms1155 := by
  apply Done.branch 5 11 [2080, 2082, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1153
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1154
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1154
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1154
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1154
def ms1156 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672, 2176, 2304, 4226]
theorem n1156 : Done ms1156 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1156
def ms1157 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672, 2176, 2304]
theorem n1157 : Done ms1157 := by
  apply Done.branch 7 12 [4224, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1155
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1156
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1156
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1156
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1156
def ms1158 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672, 2176, 2306]
theorem n1158 : Done ms1158 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1158
def ms1159 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672, 2176]
theorem n1159 : Done ms1159 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1157
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1158
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1158
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1158
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1158
def ms1160 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672, 2178, 2308]
theorem n1160 : Done ms1160 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1160
def ms1161 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672, 2178]
theorem n1161 : Done ms1161 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1158
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1160
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1160
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1160
def ms1162 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072, 4672]
theorem n1162 : Done ms1162 := by
  apply Done.branch 7 11 [2176, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1159
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1161
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1161
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1161
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1161
def ms1163 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3072]
theorem n1163 : Done ms1163 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n832
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1084
  · exact Done.rename 0xcb9a876543120 (by decide +kernel) n1084
  · exact Done.rename 0xcb9a876541320 (by decide +kernel) n1084
  · exact Done.rename 0xcb9a876514320 (by decide +kernel) n1084
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1162
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1162
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1162
def ms1164 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4610, 1028, 1032, 4112, 1040]
theorem n1164 : Done ms1164 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1164
def ms1165 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4610, 1028, 1032, 4112, 1104]
theorem n1165 : Done ms1165 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1165
def ms1166 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4610, 1028, 1032, 4112]
theorem n1166 : Done ms1166 := by
  apply Done.branch 4 10 [1040, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1164
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1165
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1165
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1165
def ms1167 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4610, 1028, 1032, 4176]
theorem n1167 : Done ms1167 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1167
def ms1168 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4610, 1028, 1032]
theorem n1168 : Done ms1168 := by
  apply Done.branch 4 12 [4112, 4176, 4240, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1166
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1167
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1167
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1167
def ms1169 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4610, 1028, 1096]
theorem n1169 : Done ms1169 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1169
def ms1170 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4610, 1028]
theorem n1170 : Done ms1170 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1168
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1169
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1169
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1169
def ms1171 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4610, 1092]
theorem n1171 : Done ms1171 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1171
def ms1172 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4610]
theorem n1172 : Done ms1172 := by
  apply Done.branch 2 10 [1028, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1170
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1171
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1171
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1171
def ms1173 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4612, 1032, 1040]
theorem n1173 : Done ms1173 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1173
def ms1174 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4612, 1032, 1104]
theorem n1174 : Done ms1174 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1174
def ms1175 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4612, 1032]
theorem n1175 : Done ms1175 := by
  apply Done.branch 4 10 [1040, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1173
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1174
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1174
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1174
def ms1176 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4612, 1096]
theorem n1176 : Done ms1176 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1176
def ms1177 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4612]
theorem n1177 : Done ms1177 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1175
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1176
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1176
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1176
def ms1178 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4672, 2176, 2304]
theorem n1178 : Done ms1178 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1178
def ms1179 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4672, 2176, 2308]
theorem n1179 : Done ms1179 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1179
def ms1180 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4672, 2176]
theorem n1180 : Done ms1180 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1178
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1179
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1179
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1179
def ms1181 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4672, 2180]
theorem n1181 : Done ms1181 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1181
def ms1182 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074, 4672]
theorem n1182 : Done ms1182 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1180
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1181
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1181
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1181
def ms1183 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3074]
theorem n1183 : Done ms1183 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1132
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1172
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1177
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1177
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1177
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1182
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1182
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1182
def ms1184 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2176, 4352, 2304, 4224]
theorem n1184 : Done ms1184 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1184
def ms1185 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2176, 4352, 2304, 4226]
theorem n1185 : Done ms1185 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1185
def ms1186 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2176, 4352, 2304]
theorem n1186 : Done ms1186 := by
  apply Done.branch 7 12 [4224, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1184
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1185
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1185
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1185
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1185
def ms1187 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2176, 4352, 2306]
theorem n1187 : Done ms1187 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1187
def ms1188 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2176, 4352]
theorem n1188 : Done ms1188 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1186
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1187
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1187
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1187
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1187
def ms1189 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2176, 4354]
theorem n1189 : Done ms1189 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1189
def ms1190 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2176]
theorem n1190 : Done ms1190 := by
  apply Done.branch 8 12 [4352, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1188
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1189
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1189
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1189
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1189
def ms1191 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2178, 2304, 4228]
theorem n1191 : Done ms1191 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1191
def ms1192 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2178, 2304]
theorem n1192 : Done ms1192 := by
  apply Done.branch 7 12 [4224, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1187
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1191
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1191
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1191
def ms1193 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2178, 2308]
theorem n1193 : Done ms1193 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1193
def ms1194 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608, 2178]
theorem n1194 : Done ms1194 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1192
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1193
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1193
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1193
def ms1195 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4608]
theorem n1195 : Done ms1195 := by
  apply Done.branch 7 11 [2176, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1190
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1194
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1194
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1194
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1194
def ms1196 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4610, 4224, 4352]
theorem n1196 : Done ms1196 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1196
def ms1197 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4610, 4224, 4356]
theorem n1197 : Done ms1197 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1197
def ms1198 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4610, 4224]
theorem n1198 : Done ms1198 := by
  apply Done.branch 8 12 [4352, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1196
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1197
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1197
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1197
def ms1199 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4610, 4228]
theorem n1199 : Done ms1199 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1199
def ms1200 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4610]
theorem n1200 : Done ms1200 := by
  apply Done.branch 7 12 [4224, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1198
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1199
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1199
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1199
def ms1201 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4672, 2176, 2304]
theorem n1201 : Done ms1201 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1201
def ms1202 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4672, 2176, 2306]
theorem n1202 : Done ms1202 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1202
def ms1203 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4672, 2176]
theorem n1203 : Done ms1203 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1201
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1202
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1202
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1202
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1202
def ms1204 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4672, 2178]
theorem n1204 : Done ms1204 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1204
def ms1205 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4672]
theorem n1205 : Done ms1205 := by
  apply Done.branch 7 11 [2176, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1203
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1204
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1204
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1204
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1204
def ms1206 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4736, 2304]
theorem n1206 : Done ms1206 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1206
def ms1207 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4736, 2306]
theorem n1207 : Done ms1207 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1207
def ms1208 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136, 4736]
theorem n1208 : Done ms1208 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1206
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1207
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1207
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1207
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1207
def ms1209 : List Nat := [31, 480, 1536, 6145, 2560, 5152, 3136]
theorem n1209 : Done ms1209 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1195
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1200
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1200
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1200
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1200
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1205
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1208
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1208
def ms1210 : List Nat := [31, 480, 1536, 6145, 2560, 5152]
theorem n1210 : Done ms1210 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1163
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1183
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1183
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1183
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1183
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1209
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1209
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1209
def ms1211 : List Nat := [31, 480, 1536, 6145, 2560]
theorem n1211 : Done ms1211 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n896
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1152
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1152
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1152
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1152
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1210
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1210
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1210
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1210
def ms1212 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3072]
theorem n1212 : Done ms1212 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n849
  · exact Done.rename 0xcb9a876543120 (by decide +kernel) n1102
  · exact Done.rename 0xcb9a876541320 (by decide +kernel) n1102
  · exact Done.rename 0xcb9a876514320 (by decide +kernel) n1102
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1172
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n1172
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1172
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1172
def ms1213 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3076, 4612, 520]
theorem n1213 : Done ms1213 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1213
def ms1214 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3076, 4612, 552]
theorem n1214 : Done ms1214 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1214
def ms1215 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3076, 4612]
theorem n1215 : Done ms1215 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1213
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1214
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1214
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1214
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1214
end EFLPairProofVijfVrij
