module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0013
public import EFL13.M33Three.PairProofVijfVrij.Part0014
public import EFL13.M33Three.PairProofVijfVrij.Part0017
public import EFL13.M33Three.PairProofVijfVrij.Part0018
public import EFL13.M33Three.WordsVijfVrij.Part0010
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1216 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3076, 4616]
theorem n1216 : Done ms1216 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1216
def ms1217 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3076, 4640]
theorem n1217 : Done ms1217 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1217
def ms1218 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3076]
theorem n1218 : Done ms1218 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n1102
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1215
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1216
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1216
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1217
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1217
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1217
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1217
def ms1219 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3104, 4640, 516, 1032]
theorem n1219 : Done ms1219 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1219
def ms1220 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3104, 4640, 516, 1096]
theorem n1220 : Done ms1220 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1220
def ms1221 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3104, 4640, 516]
theorem n1221 : Done ms1221 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1219
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1220
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1220
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1220
def ms1222 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3104, 4640, 580]
theorem n1222 : Done ms1222 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1222
def ms1223 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3104, 4640]
theorem n1223 : Done ms1223 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1221
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1222
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1222
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1222
def ms1224 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3104, 4672]
theorem n1224 : Done ms1224 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1224
def ms1225 : List Nat := [31, 480, 1536, 6145, 2562, 5122, 3104]
theorem n1225 : Done ms1225 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1172
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1217
  · exact Done.rename 0xbc9a876542310 (by decide +kernel) n1217
  · exact Done.rename 0xbc9a876524310 (by decide +kernel) n1217
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1223
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1224
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1224
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1224
def ms1226 : List Nat := [31, 480, 1536, 6145, 2562, 5122]
theorem n1226 : Done ms1226 := by
  apply Done.branch 10 11 [3072, 3076, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1212
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1218
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1218
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1218
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1225
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1225
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1225
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1225
def ms1227 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3072]
theorem n1227 : Done ms1227 := by
  apply Done.branch 9 12 [4608, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n860
  · exact Done.rename 0xcb9a876541320 (by decide +kernel) n1107
  · exact Done.rename 0xcb9a876514320 (by decide +kernel) n1107
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1177
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n1177
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1177
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1177
def ms1228 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3080, 528, 4616]
theorem n1228 : Done ms1228 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1228
def ms1229 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3080, 528, 4640]
theorem n1229 : Done ms1229 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1229
def ms1230 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3080, 528]
theorem n1230 : Done ms1230 := by
  apply Done.branch 9 12 [4608, 4616, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876541230 (by decide +kernel) n1105
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1228
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1229
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1229
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1229
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1229
def ms1231 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3080, 560]
theorem n1231 : Done ms1231 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1231
def ms1232 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3080, 4624]
theorem n1232 : Done ms1232 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1232
def ms1233 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3080]
theorem n1233 : Done ms1233 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784, 4624] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1230
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1231
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1231
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1231
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1231
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1232
def ms1234 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3104, 4616]
theorem n1234 : Done ms1234 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1234
def ms1235 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3104, 4640, 520]
theorem n1235 : Done ms1235 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1235
def ms1236 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3104, 4640, 584]
theorem n1236 : Done ms1236 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1236
def ms1237 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3104, 4640]
theorem n1237 : Done ms1237 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1235
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1236
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1236
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1236
def ms1238 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3104, 4672]
theorem n1238 : Done ms1238 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1238
def ms1239 : List Nat := [31, 480, 1536, 6145, 2562, 5124, 3104]
theorem n1239 : Done ms1239 := by
  apply Done.branch 9 12 [4608, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n1177
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1234
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1234
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1237
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1238
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1238
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1238
def ms1240 : List Nat := [31, 480, 1536, 6145, 2562, 5124]
theorem n1240 : Done ms1240 := by
  apply Done.branch 10 11 [3072, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1227
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1233
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1233
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1239
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1239
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1239
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1239
def ms1241 : List Nat := [31, 480, 1536, 6145, 2562, 5152, 3072]
theorem n1241 : Done ms1241 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n870
  · exact Done.rename 0xcb9a876543120 (by decide +kernel) n1112
  · exact Done.rename 0xcb9a876541320 (by decide +kernel) n1112
  · exact Done.rename 0xcb9a876514320 (by decide +kernel) n1112
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n1182
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1182
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1182
def ms1242 : List Nat := [31, 480, 1536, 6145, 2562, 5152, 3076, 4672]
theorem n1242 : Done ms1242 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1242
def ms1243 : List Nat := [31, 480, 1536, 6145, 2562, 5152, 3076]
theorem n1243 : Done ms1243 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n1137
  · exact Done.rename 0xcb9a876543120 (by decide +kernel) n1217
  · exact Done.rename 0xbca9876541230 (by decide +kernel) n1234
  · exact Done.rename 0xbca9876514230 (by decide +kernel) n1234
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1242
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1242
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1242
def ms1244 : List Nat := [31, 480, 1536, 6145, 2562, 5152, 3136, 4612]
theorem n1244 : Done ms1244 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1244
def ms1245 : List Nat := [31, 480, 1536, 6145, 2562, 5152, 3136, 4672]
theorem n1245 : Done ms1245 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1245
def ms1246 : List Nat := [31, 480, 1536, 6145, 2562, 5152, 3136, 4736]
theorem n1246 : Done ms1246 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1246
def ms1247 : List Nat := [31, 480, 1536, 6145, 2562, 5152, 3136]
theorem n1247 : Done ms1247 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n1200
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1244
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1244
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1244
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1245
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1246
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1246
def ms1248 : List Nat := [31, 480, 1536, 6145, 2562, 5152]
theorem n1248 : Done ms1248 := by
  apply Done.branch 10 11 [3072, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1241
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1243
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1243
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1243
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1247
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1247
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1247
def ms1249 : List Nat := [31, 480, 1536, 6145, 2562]
theorem n1249 : Done ms1249 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1152
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1226
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1240
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1240
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1240
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1248
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1248
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1248
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1248
def ms1250 : List Nat := [31, 480, 1536, 6145, 2592, 5152, 3072]
theorem n1250 : Done ms1250 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n887
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1144
  · exact Done.rename 0xcb9a876543120 (by decide +kernel) n1144
  · exact Done.rename 0xcb9a876541320 (by decide +kernel) n1144
  · exact Done.rename 0xcb9a876514320 (by decide +kernel) n1144
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n1205
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1205
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1205
def ms1251 : List Nat := [31, 480, 1536, 6145, 2592, 5152, 3074]
theorem n1251 : Done ms1251 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1144
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1223
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1237
  · exact Done.rename 0xcb9a876542310 (by decide +kernel) n1237
  · exact Done.rename 0xcb9a876524310 (by decide +kernel) n1237
  · exact Done.rename 0xcb9a875643210 (by decide +kernel) n1245
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1245
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1245
def ms1252 : List Nat := [31, 480, 1536, 6145, 2592, 5152, 3136, 4672]
theorem n1252 : Done ms1252 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1252
def ms1253 : List Nat := [31, 480, 1536, 6145, 2592, 5152, 3136, 4736]
theorem n1253 : Done ms1253 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1253
def ms1254 : List Nat := [31, 480, 1536, 6145, 2592, 5152, 3136]
theorem n1254 : Done ms1254 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n1205
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n1245
  · exact Done.rename 0xbca9875643120 (by decide +kernel) n1245
  · exact Done.rename 0xbca9875641320 (by decide +kernel) n1245
  · exact Done.rename 0xbca9875614320 (by decide +kernel) n1245
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1252
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1253
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1253
def ms1255 : List Nat := [31, 480, 1536, 6145, 2592, 5152]
theorem n1255 : Done ms1255 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1250
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1251
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1251
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1251
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1251
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1254
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1254
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1254
def ms1256 : List Nat := [31, 480, 1536, 6145, 2592, 5184, 3072]
theorem n1256 : Done ms1256 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n894
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1150
  · exact Done.rename 0xcb9a876543120 (by decide +kernel) n1150
  · exact Done.rename 0xcb9a876541320 (by decide +kernel) n1150
  · exact Done.rename 0xcb9a876514320 (by decide +kernel) n1150
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1208
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1208
def ms1257 : List Nat := [31, 480, 1536, 6145, 2592, 5184, 3074]
theorem n1257 : Done ms1257 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9875643210 (by decide +kernel) n1150
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1224
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1238
  · exact Done.rename 0xcb9a876542310 (by decide +kernel) n1238
  · exact Done.rename 0xcb9a876524310 (by decide +kernel) n1238
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1246
  · exact Done.rename 0xcb9a587643210 (by decide +kernel) n1246
def ms1258 : List Nat := [31, 480, 1536, 6145, 2592, 5184, 3200, 4864]
theorem n1258 : Done ms1258 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1258
def ms1259 : List Nat := [31, 480, 1536, 6145, 2592, 5184, 3200]
theorem n1259 : Done ms1259 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9856743210 (by decide +kernel) n1208
  · exact Done.rename 0xbca9856743210 (by decide +kernel) n1246
  · exact Done.rename 0xbca9856743120 (by decide +kernel) n1246
  · exact Done.rename 0xbca9856741320 (by decide +kernel) n1246
  · exact Done.rename 0xbca9856714320 (by decide +kernel) n1246
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n1253
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1258
def ms1260 : List Nat := [31, 480, 1536, 6145, 2592, 5184]
theorem n1260 : Done ms1260 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1256
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1257
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1257
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1257
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1257
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1259
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1259
def ms1261 : List Nat := [31, 480, 1536, 6145, 2592]
theorem n1261 : Done ms1261 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1210
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1248
  · exact Done.rename 0xbc9a876543120 (by decide +kernel) n1248
  · exact Done.rename 0xbc9a876541320 (by decide +kernel) n1248
  · exact Done.rename 0xbc9a876514320 (by decide +kernel) n1248
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1255
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1260
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1260
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1260
def ms1262 : List Nat := [31, 480, 1536, 6145]
theorem n1262 : Done ms1262 := by
  apply Done.branch 9 11 [2560, 2562, 2564, 2568, 2576, 2592, 2624, 2688, 2816] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1211
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1249
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1249
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1249
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1249
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1261
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1261
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1261
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1261
def ms1263 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3072, 4736, 768, 1280]
theorem n1263 : Done ms1263 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1263
def ms1264 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3072, 4736, 768, 1281]
theorem n1264 : Done ms1264 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1264
def ms1265 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3072, 4736, 768]
theorem n1265 : Done ms1265 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1263
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1264
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1264
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1264
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1264
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1264
def ms1266 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3072, 4736, 769]
theorem n1266 : Done ms1266 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1266
def ms1267 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3072, 4736]
theorem n1267 : Done ms1267 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1265
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1266
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1266
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1266
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1266
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1266
def ms1268 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3072]
theorem n1268 : Done ms1268 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n915
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n1162
  · exact Done.rename 0xca9b876543201 (by decide +kernel) n1162
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1162
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1162
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1162
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1267
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1267
def ms1269 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4609, 640, 768, 1152]
theorem n1269 : Done ms1269 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1269
def ms1270 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4609, 640, 768, 1154]
theorem n1270 : Done ms1270 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1270
def ms1271 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4609, 640, 768]
theorem n1271 : Done ms1271 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1269
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1270
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1270
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1270
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1270
def ms1272 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4609, 640, 770]
theorem n1272 : Done ms1272 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1272
def ms1273 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4609, 640]
theorem n1273 : Done ms1273 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1271
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1272
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1272
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1272
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1272
def ms1274 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4609, 642]
theorem n1274 : Done ms1274 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1274
def ms1275 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4609]
theorem n1275 : Done ms1275 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1273
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1274
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1274
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1274
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1274
def ms1276 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4610, 516]
theorem n1276 : Done ms1276 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1276
def ms1277 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4610, 548]
theorem n1277 : Done ms1277 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1277
def ms1278 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4610, 644]
theorem n1278 : Done ms1278 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1278
def ms1279 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4610]
theorem n1279 : Done ms1279 := by
  apply Done.branch 2 9 [516, 548, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1276
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1277
  · exact Done.rename 0xcab9875643210 (by decide +kernel) n1277
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1278
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1278
end EFLPairProofVijfVrij
