module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0015
public import EFL13.M33Three.PairProofVijfVrij.Part0020
public import EFL13.M33Three.WordsVijfVrij.Part0011
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1344 : List Nat := [31, 480, 1536, 6176, 2624, 5184, 3200]
theorem n1344 : Done ms1344 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1341
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1342
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1342
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1342
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1342
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1342
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1343
def ms1345 : List Nat := [31, 480, 1536, 6176, 2624, 5184]
theorem n1345 : Done ms1345 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1337
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1339
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1339
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1339
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1339
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1339
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1344
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1344
def ms1346 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 768, 1280, 3072, 4609]
theorem n1346 : Done ms1346 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1346
def ms1347 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 768, 1280, 3072]
theorem n1347 : Done ms1347 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9867543210 (by decide +kernel) n960
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1346
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1346
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1346
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1346
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1346
def ms1348 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 768, 1280, 3073]
theorem n1348 : Done ms1348 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1348
def ms1349 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 768, 1280]
theorem n1349 : Done ms1349 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1347
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1348
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1348
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1348
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1348
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1348
def ms1350 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 768, 1281, 3072]
theorem n1350 : Done ms1350 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1350
def ms1351 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 768, 1281, 3074]
theorem n1351 : Done ms1351 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1351
def ms1352 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 768, 1281]
theorem n1352 : Done ms1352 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1350
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1351
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1351
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1351
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1351
def ms1353 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 768, 3328]
theorem n1353 : Done ms1353 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1353
def ms1354 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 768]
theorem n1354 : Done ms1354 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1349
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1352
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1352
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1352
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1352
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1352
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1353
def ms1355 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 769, 1282]
theorem n1355 : Done ms1355 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1355
def ms1356 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 769, 3328]
theorem n1356 : Done ms1356 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1356
def ms1357 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 769]
theorem n1357 : Done ms1357 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbc9a867543210 (by decide +kernel) n1352
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1355
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1355
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1355
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1355
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1356
def ms1358 : List Nat := [31, 480, 1536, 6176, 2624, 5248, 4864]
theorem n1358 : Done ms1358 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a687543210 (by decide +kernel) n1296
  · exact Done.rename 0xcb9a687543210 (by decide +kernel) n1332
  · exact Done.rename 0xcb9a687543201 (by decide +kernel) n1332
  · exact Done.rename 0xcb9a687543021 (by decide +kernel) n1332
  · exact Done.rename 0xcb9a687540321 (by decide +kernel) n1332
  · exact Done.rename 0xcb9a687504321 (by decide +kernel) n1332
  · exact Done.rename 0xcb9a687543210 (by decide +kernel) n1343
def ms1359 : List Nat := [31, 480, 1536, 6176, 2624, 5248]
theorem n1359 : Done ms1359 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1354
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1357
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1357
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1357
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1357
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1357
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1358
def ms1360 : List Nat := [31, 480, 1536, 6176, 2624]
theorem n1360 : Done ms1360 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1298
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n1334
  · exact Done.rename 0xbc9a876543201 (by decide +kernel) n1334
  · exact Done.rename 0xbc9a876543021 (by decide +kernel) n1334
  · exact Done.rename 0xbc9a876540321 (by decide +kernel) n1334
  · exact Done.rename 0xbc9a876504321 (by decide +kernel) n1334
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1345
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1359
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1359
def ms1361 : List Nat := [31, 480, 1536, 6176]
theorem n1361 : Done ms1361 := by
  apply Done.branch 9 11 [2560, 2561, 2562, 2564, 2568, 2576, 2624, 2688, 2816] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1299
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1335
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1335
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1335
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1335
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1335
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1360
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1360
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1360
def ms1362 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1056, 2304, 4224, 640]
theorem n1362 : Done ms1362 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1362
def ms1363 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1056, 2304, 4224, 641]
theorem n1363 : Done ms1363 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1363
def ms1364 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1056, 2304, 4224]
theorem n1364 : Done ms1364 := by
  apply Done.branch 7 9 [640, 641, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1362
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1363
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1363
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1363
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1363
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1363
def ms1365 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1056, 2304, 4225]
theorem n1365 : Done ms1365 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1365
def ms1366 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1056, 2304]
theorem n1366 : Done ms1366 := by
  apply Done.branch 7 12 [4224, 4225, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1364
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1365
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1365
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1365
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1365
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1365
def ms1367 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1056, 2305, 768]
theorem n1367 : Done ms1367 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1367
def ms1368 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1056, 2305, 770]
theorem n1368 : Done ms1368 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1368
def ms1369 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1056, 2305]
theorem n1369 : Done ms1369 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1367
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1368
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1368
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1368
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1368
def ms1370 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1056]
theorem n1370 : Done ms1370 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1366
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1369
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1369
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1369
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1369
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1369
def ms1371 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1057, 1152, 2080]
theorem n1371 : Done ms1371 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1371
def ms1372 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1057, 1152, 2082]
theorem n1372 : Done ms1372 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1372
def ms1373 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1057, 1152]
theorem n1373 : Done ms1373 := by
  apply Done.branch 5 11 [2080, 2082, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1371
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1372
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1372
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1372
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1372
def ms1374 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1057, 1154]
theorem n1374 : Done ms1374 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1374
def ms1375 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576, 1057]
theorem n1375 : Done ms1375 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1373
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1374
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1374
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1374
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1374
def ms1376 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 576]
theorem n1376 : Done ms1376 := by
  apply Done.branch 5 10 [1056, 1057, 1058, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1370
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1375
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1375
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1375
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1375
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1375
def ms1377 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4160, 1056]
theorem n1377 : Done ms1377 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1377
def ms1378 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4160, 1057]
theorem n1378 : Done ms1378 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1378
def ms1379 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4160, 1058]
theorem n1379 : Done ms1379 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1379
def ms1380 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4160]
theorem n1380 : Done ms1380 := by
  apply Done.branch 5 10 [1056, 1057, 1058, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1377
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1378
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1379
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1379
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1379
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1379
def ms1381 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4162]
theorem n1381 : Done ms1381 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1381
def ms1382 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 768]
theorem n1382 : Done ms1382 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1380
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1381
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1381
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1381
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1381
def ms1383 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 770, 1280]
theorem n1383 : Done ms1383 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1383
def ms1384 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 770, 1281]
theorem n1384 : Done ms1384 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1384
def ms1385 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 770, 1284]
theorem n1385 : Done ms1385 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1385
def ms1386 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112, 770]
theorem n1386 : Done ms1386 := by
  apply Done.branch 8 10 [1280, 1281, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1383
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1384
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1385
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1385
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1385
def ms1387 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2112]
theorem n1387 : Done ms1387 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1382
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1386
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1386
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1386
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1386
def ms1388 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2114, 4160, 2080]
theorem n1388 : Done ms1388 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1388
def ms1389 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2114, 4160, 2081]
theorem n1389 : Done ms1389 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1389
def ms1390 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2114, 4160, 2084]
theorem n1390 : Done ms1390 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1390
def ms1391 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2114, 4160]
theorem n1391 : Done ms1391 := by
  apply Done.branch 5 11 [2080, 2081, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1388
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1389
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1390
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1390
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1390
def ms1392 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2114, 4164]
theorem n1392 : Done ms1392 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1392
def ms1393 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640, 2114]
theorem n1393 : Done ms1393 := by
  apply Done.branch 6 12 [4160, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1391
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1392
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1392
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1392
def ms1394 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 640]
theorem n1394 : Done ms1394 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1387
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1393
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1393
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1393
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1393
def ms1395 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 642, 768, 1152]
theorem n1395 : Done ms1395 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1395
def ms1396 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 642, 768, 1153]
theorem n1396 : Done ms1396 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1396
def ms1397 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 642, 768, 1156]
theorem n1397 : Done ms1397 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1397
def ms1398 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 642, 768]
theorem n1398 : Done ms1398 := by
  apply Done.branch 7 10 [1152, 1153, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1395
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1396
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1397
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1397
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1397
def ms1399 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 642, 772, 72]
theorem n1399 : Done ms1399 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1399
def ms1400 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 642, 772, 2120]
theorem n1400 : Done ms1400 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1400
def ms1401 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 642, 772]
theorem n1401 : Done ms1401 := by
  apply Done.branch 3 6 [72, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1399
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1400
  · exact Done.rename 0xbca9786543120 (by decide +kernel) n1400
def ms1402 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577, 642]
theorem n1402 : Done ms1402 := by
  apply Done.branch 8 9 [768, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1398
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1401
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1401
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1401
def ms1403 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352, 577]
theorem n1403 : Done ms1403 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1394
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1402
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1402
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1402
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1402
def ms1404 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4352]
theorem n1404 : Done ms1404 := by
  apply Done.branch 6 9 [576, 577, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1376
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1403
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1403
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1403
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1403
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1403
def ms1405 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4128, 1280, 4160, 2304, 4226]
theorem n1405 : Done ms1405 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1405
def ms1406 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4128, 1280, 4160, 2304]
theorem n1406 : Done ms1406 := by
  apply Done.branch 7 12 [4224, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9cab685743210 (by decide +kernel) n1377
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1405
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1405
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1405
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1405
def ms1407 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4128, 1280, 4160, 2306]
theorem n1407 : Done ms1407 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1407
end EFLPairProofVijfVrij
