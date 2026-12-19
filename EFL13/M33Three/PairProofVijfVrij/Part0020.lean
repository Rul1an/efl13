module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0014
public import EFL13.M33Three.PairProofVijfVrij.Part0015
public import EFL13.M33Three.PairProofVijfVrij.Part0018
public import EFL13.M33Three.PairProofVijfVrij.Part0019
public import EFL13.M33Three.WordsVijfVrij.Part0010
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1280 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4736, 1280]
theorem n1280 : Done ms1280 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1280
def ms1281 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4736, 1282]
theorem n1281 : Done ms1281 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1281
def ms1282 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073, 4736]
theorem n1282 : Done ms1282 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1280
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1281
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1281
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1281
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1281
def ms1283 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3073]
theorem n1283 : Done ms1283 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1195
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1275
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1279
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1279
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1279
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1279
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1282
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1282
def ms1284 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 768, 4608, 544, 1280]
theorem n1284 : Done ms1284 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1284
def ms1285 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 768, 4608, 544, 1281]
theorem n1285 : Done ms1285 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1285
def ms1286 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 768, 4608, 544]
theorem n1286 : Done ms1286 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1284
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1285
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1285
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1285
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1285
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1285
def ms1287 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 768, 4608, 545]
theorem n1287 : Done ms1287 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1287
def ms1288 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 768, 4608]
theorem n1288 : Done ms1288 := by
  apply Done.branch 5 9 [544, 545, 546, 548, 552, 560] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1286
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1287
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1287
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1287
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1287
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1287
def ms1289 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 768, 4609]
theorem n1289 : Done ms1289 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1289
def ms1290 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 768, 4736]
theorem n1290 : Done ms1290 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1290
def ms1291 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 768]
theorem n1291 : Done ms1291 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1288
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1289
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1289
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1289
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1289
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1289
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1290
def ms1292 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 769, 4608]
theorem n1292 : Done ms1292 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1292
def ms1293 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 769, 4610]
theorem n1293 : Done ms1293 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1293
def ms1294 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 769, 4736]
theorem n1294 : Done ms1294 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1294
def ms1295 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 769]
theorem n1295 : Done ms1295 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1292
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1293
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1293
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1293
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1293
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1294
def ms1296 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200, 4864]
theorem n1296 : Done ms1296 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1296
def ms1297 : List Nat := [31, 480, 1536, 6176, 2560, 5184, 3200]
theorem n1297 : Done ms1297 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1291
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1295
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1295
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1295
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1295
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1295
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1296
def ms1298 : List Nat := [31, 480, 1536, 6176, 2560, 5184]
theorem n1298 : Done ms1298 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1268
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1283
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1283
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1283
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1283
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1283
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1297
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1297
def ms1299 : List Nat := [31, 480, 1536, 6176, 2560]
theorem n1299 : Done ms1299 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n966
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1210
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1210
  · exact Done.rename 0xcab9876543021 (by decide +kernel) n1210
  · exact Done.rename 0xcab9876540321 (by decide +kernel) n1210
  · exact Done.rename 0xcab9876504321 (by decide +kernel) n1210
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1298
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1298
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1298
def ms1300 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3072]
theorem n1300 : Done ms1300 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n932
  · exact Done.rename 0xca9b876543201 (by decide +kernel) n1172
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1172
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1172
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1172
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1275
  · exact Done.rename 0xcb9a867543210 (by decide +kernel) n1275
  · exact Done.rename 0xcb9a687543210 (by decide +kernel) n1275
def ms1301 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074, 4610, 576, 1152]
theorem n1301 : Done ms1301 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1301
def ms1302 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074, 4610, 576, 1156]
theorem n1302 : Done ms1302 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1302
def ms1303 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074, 4610, 576]
theorem n1303 : Done ms1303 := by
  apply Done.branch 7 10 [1152, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1301
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1302
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1302
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1302
def ms1304 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074, 4610, 580]
theorem n1304 : Done ms1304 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1304
def ms1305 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074, 4610]
theorem n1305 : Done ms1305 := by
  apply Done.branch 6 9 [576, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1303
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1304
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1304
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1304
def ms1306 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074, 4612, 2056]
theorem n1306 : Done ms1306 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1306
def ms1307 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074, 4612, 2120]
theorem n1307 : Done ms1307 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1307
def ms1308 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074, 4612]
theorem n1308 : Done ms1308 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1306
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1307
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1307
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1307
def ms1309 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074, 4672]
theorem n1309 : Done ms1309 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1309
def ms1310 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3074]
theorem n1310 : Done ms1310 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543201 (by decide +kernel) n1172
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1305
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1308
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1308
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1308
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1309
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1309
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1309
def ms1311 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3136, 4672, 640]
theorem n1311 : Done ms1311 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1311
def ms1312 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3136, 4672, 642]
theorem n1312 : Done ms1312 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1312
def ms1313 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3136, 4672]
theorem n1313 : Done ms1313 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1311
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1312
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1312
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1312
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1312
def ms1314 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3136, 4736]
theorem n1314 : Done ms1314 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1314
def ms1315 : List Nat := [31, 480, 1536, 6176, 2561, 5121, 3136]
theorem n1315 : Done ms1315 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1275
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1309
  · exact Done.rename 0xbc9a876543120 (by decide +kernel) n1309
  · exact Done.rename 0xbc9a876541320 (by decide +kernel) n1309
  · exact Done.rename 0xbc9a876514320 (by decide +kernel) n1309
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1313
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1314
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1314
def ms1316 : List Nat := [31, 480, 1536, 6176, 2561, 5121]
theorem n1316 : Done ms1316 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1300
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1310
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1310
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1310
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1310
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1315
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1315
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1315
def ms1317 : List Nat := [31, 480, 1536, 6176, 2561, 5122, 3072]
theorem n1317 : Done ms1317 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n946
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1177
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1177
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1177
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1279
  · exact Done.rename 0xcb9a867543210 (by decide +kernel) n1279
  · exact Done.rename 0xcb9a687543210 (by decide +kernel) n1279
def ms1318 : List Nat := [31, 480, 1536, 6176, 2561, 5122, 3076, 4616]
theorem n1318 : Done ms1318 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1318
def ms1319 : List Nat := [31, 480, 1536, 6176, 2561, 5122, 3076, 4672]
theorem n1319 : Done ms1319 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1319
def ms1320 : List Nat := [31, 480, 1536, 6176, 2561, 5122, 3076]
theorem n1320 : Done ms1320 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543012 (by decide +kernel) n1177
  · exact Done.rename 0xcb9a876543021 (by decide +kernel) n1308
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1318
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1318
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1319
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1319
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1319
def ms1321 : List Nat := [31, 480, 1536, 6176, 2561, 5122, 3136, 4672]
theorem n1321 : Done ms1321 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1321
def ms1322 : List Nat := [31, 480, 1536, 6176, 2561, 5122, 3136, 4736]
theorem n1322 : Done ms1322 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1322
def ms1323 : List Nat := [31, 480, 1536, 6176, 2561, 5122, 3136]
theorem n1323 : Done ms1323 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543201 (by decide +kernel) n1279
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n1319
  · exact Done.rename 0xbc9a876542301 (by decide +kernel) n1319
  · exact Done.rename 0xbc9a876524301 (by decide +kernel) n1319
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1321
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1322
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1322
def ms1324 : List Nat := [31, 480, 1536, 6176, 2561, 5122]
theorem n1324 : Done ms1324 := by
  apply Done.branch 10 11 [3072, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1317
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1320
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1320
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1320
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1323
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1323
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1323
def ms1325 : List Nat := [31, 480, 1536, 6176, 2561, 5184, 3072]
theorem n1325 : Done ms1325 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n953
  · exact Done.rename 0xca9b876543201 (by decide +kernel) n1182
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1182
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1182
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1182
  · exact Done.rename 0xcb9a867543210 (by decide +kernel) n1282
  · exact Done.rename 0xcb9a687543210 (by decide +kernel) n1282
def ms1326 : List Nat := [31, 480, 1536, 6176, 2561, 5184, 3074, 4736]
theorem n1326 : Done ms1326 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1326
def ms1327 : List Nat := [31, 480, 1536, 6176, 2561, 5184, 3074]
theorem n1327 : Done ms1327 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543201 (by decide +kernel) n1200
  · exact Done.rename 0xcb9a876543201 (by decide +kernel) n1309
  · exact Done.rename 0xcb9a876543102 (by decide +kernel) n1319
  · exact Done.rename 0xcb9a876541302 (by decide +kernel) n1319
  · exact Done.rename 0xcb9a876514302 (by decide +kernel) n1319
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1326
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1326
def ms1328 : List Nat := [31, 480, 1536, 6176, 2561, 5184, 3200, 768, 4610]
theorem n1328 : Done ms1328 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1328
def ms1329 : List Nat := [31, 480, 1536, 6176, 2561, 5184, 3200, 768, 4736]
theorem n1329 : Done ms1329 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1329
def ms1330 : List Nat := [31, 480, 1536, 6176, 2561, 5184, 3200, 768]
theorem n1330 : Done ms1330 := by
  apply Done.branch 9 12 [4608, 4610, 4612, 4616, 4624, 4736] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9867543210 (by decide +kernel) n1289
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1328
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1328
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1328
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1328
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1329
def ms1331 : List Nat := [31, 480, 1536, 6176, 2561, 5184, 3200, 770]
theorem n1331 : Done ms1331 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1331
def ms1332 : List Nat := [31, 480, 1536, 6176, 2561, 5184, 3200, 4864]
theorem n1332 : Done ms1332 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1332
def ms1333 : List Nat := [31, 480, 1536, 6176, 2561, 5184, 3200]
theorem n1333 : Done ms1333 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1330
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1331
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1331
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1331
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1331
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1332
def ms1334 : List Nat := [31, 480, 1536, 6176, 2561, 5184]
theorem n1334 : Done ms1334 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1325
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1327
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1327
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1327
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1327
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1333
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1333
def ms1335 : List Nat := [31, 480, 1536, 6176, 2561]
theorem n1335 : Done ms1335 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b876543210 (by decide +kernel) n1210
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1316
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1324
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1324
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1324
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1324
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1334
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1334
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1334
def ms1336 : List Nat := [31, 480, 1536, 6176, 2624, 5184, 3072, 4736]
theorem n1336 : Done ms1336 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a867543210 (by decide +kernel) n1290
  · exact Done.rename 0xcb9a867543210 (by decide +kernel) n1294
  · exact Done.rename 0xcb9a867543201 (by decide +kernel) n1294
  · exact Done.rename 0xcb9a867543021 (by decide +kernel) n1294
  · exact Done.rename 0xcb9a867540321 (by decide +kernel) n1294
  · exact Done.rename 0xcb9a867504321 (by decide +kernel) n1294
def ms1337 : List Nat := [31, 480, 1536, 6176, 2624, 5184, 3072]
theorem n1337 : Done ms1337 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n959
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n1205
  · exact Done.rename 0xca9b876543201 (by decide +kernel) n1205
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1205
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1205
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1205
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1336
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1336
def ms1338 : List Nat := [31, 480, 1536, 6176, 2624, 5184, 3073, 4736]
theorem n1338 : Done ms1338 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1338
def ms1339 : List Nat := [31, 480, 1536, 6176, 2624, 5184, 3073]
theorem n1339 : Done ms1339 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1205
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1313
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1321
  · exact Done.rename 0xcb9a876543120 (by decide +kernel) n1321
  · exact Done.rename 0xcb9a876541320 (by decide +kernel) n1321
  · exact Done.rename 0xcb9a876514320 (by decide +kernel) n1321
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1338
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1338
def ms1340 : List Nat := [31, 480, 1536, 6176, 2624, 5184, 3200, 768, 4736]
theorem n1340 : Done ms1340 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1340
def ms1341 : List Nat := [31, 480, 1536, 6176, 2624, 5184, 3200, 768]
theorem n1341 : Done ms1341 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9867543210 (by decide +kernel) n1290
  · exact Done.rename 0xbca9867543210 (by decide +kernel) n1329
  · exact Done.rename 0xbca9867543201 (by decide +kernel) n1329
  · exact Done.rename 0xbca9867543021 (by decide +kernel) n1329
  · exact Done.rename 0xbca9867540321 (by decide +kernel) n1329
  · exact Done.rename 0xbca9867504321 (by decide +kernel) n1329
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1340
def ms1342 : List Nat := [31, 480, 1536, 6176, 2624, 5184, 3200, 769]
theorem n1342 : Done ms1342 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1342
def ms1343 : List Nat := [31, 480, 1536, 6176, 2624, 5184, 3200, 4864]
theorem n1343 : Done ms1343 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1343
end EFLPairProofVijfVrij
