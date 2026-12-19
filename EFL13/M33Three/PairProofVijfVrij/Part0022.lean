module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0021
public import EFL13.M33Three.WordsVijfVrij.Part0011
public import EFL13.M33Three.WordsVijfVrij.Part0012
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1408 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4128, 1280, 4160]
theorem n1408 : Done ms1408 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1406
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1407
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1407
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1407
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1407
def ms1409 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4128, 1280, 4162]
theorem n1409 : Done ms1409 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1409
def ms1410 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4128, 1280]
theorem n1410 : Done ms1410 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1408
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1409
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1409
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1409
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1409
def ms1411 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4128, 1282]
theorem n1411 : Done ms1411 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1411
def ms1412 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4128]
theorem n1412 : Done ms1412 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1410
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1411
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1411
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1411
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1411
def ms1413 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4130, 1152]
theorem n1413 : Done ms1413 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1413
def ms1414 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4130, 1153]
theorem n1414 : Done ms1414 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1414
def ms1415 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4130, 1156]
theorem n1415 : Done ms1415 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1415
def ms1416 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768, 4130]
theorem n1416 : Done ms1416 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1413
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1414
  · exact Done.rename 0xcba9576843201 (by decide +kernel) n1414
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1415
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1415
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1415
def ms1417 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 768]
theorem n1417 : Done ms1417 := by
  apply Done.branch 5 12 [4128, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1412
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1416
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1416
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1416
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1416
def ms1418 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 770, 1280, 2304, 4128]
theorem n1418 : Done ms1418 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1418
def ms1419 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 770, 1280, 2304, 4130]
theorem n1419 : Done ms1419 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1419
def ms1420 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 770, 1280, 2304, 4132]
theorem n1420 : Done ms1420 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1420
def ms1421 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 770, 1280, 2304]
theorem n1421 : Done ms1421 := by
  apply Done.branch 5 12 [4128, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1418
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1419
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1420
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1420
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1420
def ms1422 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 770, 1280, 2308]
theorem n1422 : Done ms1422 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1422
def ms1423 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 770, 1280]
theorem n1423 : Done ms1423 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1421
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1422
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1422
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1422
def ms1424 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 770, 1284]
theorem n1424 : Done ms1424 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1424
def ms1425 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353, 770]
theorem n1425 : Done ms1425 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1423
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1424
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1424
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1424
def ms1426 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176, 4353]
theorem n1426 : Done ms1426 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1417
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1425
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1425
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1425
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1425
def ms1427 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2176]
theorem n1427 : Done ms1427 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1404
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1426
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1426
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1426
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1426
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1426
def ms1428 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080, 1152, 2112, 4353]
theorem n1428 : Done ms1428 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1428
def ms1429 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080, 1152, 2112, 4354]
theorem n1429 : Done ms1429 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1429
def ms1430 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080, 1152, 2112]
theorem n1430 : Done ms1430 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ab865743210 (by decide +kernel) n1377
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1428
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1429
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1429
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1429
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1429
def ms1431 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080, 1152, 2114]
theorem n1431 : Done ms1431 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1431
def ms1432 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080, 1152]
theorem n1432 : Done ms1432 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1430
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1431
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1431
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1431
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1431
def ms1433 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080, 1154, 1280]
theorem n1433 : Done ms1433 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1433
def ms1434 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080, 1154, 1281]
theorem n1434 : Done ms1434 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1434
def ms1435 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080, 1154, 1284]
theorem n1435 : Done ms1435 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1435
def ms1436 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080, 1154]
theorem n1436 : Done ms1436 := by
  apply Done.branch 8 10 [1280, 1281, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1433
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1434
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1435
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1435
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1435
def ms1437 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2080]
theorem n1437 : Done ms1437 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1432
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1436
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1436
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1436
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1436
def ms1438 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2082, 2112]
theorem n1438 : Done ms1438 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1438
def ms1439 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2082, 2116]
theorem n1439 : Done ms1439 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1439
def ms1440 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640, 2082]
theorem n1440 : Done ms1440 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1438
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1439
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1439
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1439
def ms1441 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 640]
theorem n1441 : Done ms1441 := by
  apply Done.branch 5 11 [2080, 2082, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1437
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1440
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1440
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1440
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1440
def ms1442 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 642, 4160, 4100]
theorem n1442 : Done ms1442 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1442
def ms1443 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 642, 4160, 4132]
theorem n1443 : Done ms1443 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1443
def ms1444 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 642, 4160]
theorem n1444 : Done ms1444 := by
  apply Done.branch 2 12 [4100, 4132, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1442
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1443
  · exact Done.rename 0xc9ab576843201 (by decide +kernel) n1443
def ms1445 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 642, 4161]
theorem n1445 : Done ms1445 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1445
def ms1446 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 642, 4164]
theorem n1446 : Done ms1446 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1446
def ms1447 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224, 642]
theorem n1447 : Done ms1447 := by
  apply Done.branch 6 12 [4160, 4161, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1444
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1445
  · exact Done.rename 0xc9ab576843201 (by decide +kernel) n1445
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1446
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1446
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1446
def ms1448 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304, 4224]
theorem n1448 : Done ms1448 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1441
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1447
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1447
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1447
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1447
def ms1449 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2304]
theorem n1449 : Done ms1449 := by
  apply Done.branch 7 12 [4224, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1448
  · exact Done.rename 0xc9ab586743201 (by decide +kernel) n1425
  · exact Done.rename 0xc9ab586743021 (by decide +kernel) n1425
  · exact Done.rename 0xc9ab586740321 (by decide +kernel) n1425
  · exact Done.rename 0xc9ab586704321 (by decide +kernel) n1425
def ms1450 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4128, 576, 2080]
theorem n1450 : Done ms1450 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1450
def ms1451 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4128, 576, 2084]
theorem n1451 : Done ms1451 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1451
def ms1452 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4128, 576]
theorem n1452 : Done ms1452 := by
  apply Done.branch 5 11 [2080, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1450
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1451
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1451
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1451
def ms1453 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4128, 577]
theorem n1453 : Done ms1453 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1453
def ms1454 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4128, 580]
theorem n1454 : Done ms1454 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1454
def ms1455 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4128]
theorem n1455 : Done ms1455 := by
  apply Done.branch 6 9 [576, 577, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1452
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1453
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n1453
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1454
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1454
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1454
def ms1456 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4129, 4352]
theorem n1456 : Done ms1456 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1456
def ms1457 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4129, 4356]
theorem n1457 : Done ms1457 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1457
def ms1458 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4129]
theorem n1458 : Done ms1458 := by
  apply Done.branch 8 12 [4352, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1456
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1457
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1457
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1457
def ms1459 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306, 4132]
theorem n1459 : Done ms1459 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1459
def ms1460 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177, 2306]
theorem n1460 : Done ms1460 := by
  apply Done.branch 5 12 [4128, 4129, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1455
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1458
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n1458
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1459
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1459
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1459
def ms1461 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088, 2177]
theorem n1461 : Done ms1461 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1449
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1460
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1460
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1460
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1460
def ms1462 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1088]
theorem n1462 : Done ms1462 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1427
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1461
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1461
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1461
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1461
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1461
def ms1463 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 576, 1056, 2176]
theorem n1463 : Done ms1463 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1463
def ms1464 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 576, 1056, 2177]
theorem n1464 : Done ms1464 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1464
def ms1465 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 576, 1056, 2178]
theorem n1465 : Done ms1465 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1465
def ms1466 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 576, 1056]
theorem n1466 : Done ms1466 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1463
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1464
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1465
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1465
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1465
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1465
def ms1467 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 576, 1058, 513]
theorem n1467 : Done ms1467 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1467
def ms1468 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 576, 1058, 641]
theorem n1468 : Done ms1468 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1468
def ms1469 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 576, 1058]
theorem n1469 : Done ms1469 := by
  apply Done.branch 0 9 [513, 641, 769] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1467
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1468
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1468
def ms1470 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 576]
theorem n1470 : Done ms1470 := by
  apply Done.branch 5 10 [1056, 1058, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1466
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1469
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1469
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1469
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1469
def ms1471 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 130, 258]
theorem n1471 : Done ms1471 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1471
end EFLPairProofVijfVrij
