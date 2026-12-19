module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0022
public import EFL13.M33Three.WordsVijfVrij.Part0012
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1472 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 130, 2306]
theorem n1472 : Done ms1472 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1472
def ms1473 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 130]
theorem n1473 : Done ms1473 := by
  apply Done.branch 1 8 [258, 2306, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1471
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1472
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1472
def ms1474 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 2178]
theorem n1474 : Done ms1474 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1474
def ms1475 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 578, 33]
theorem n1475 : Done ms1475 := by
  apply Done.branch 1 7 [130, 2178, 4226] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1473
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1474
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1474
def ms1476 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 578, 2081]
theorem n1476 : Done ms1476 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1476
def ms1477 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160, 578]
theorem n1477 : Done ms1477 := by
  apply Done.branch 0 5 [33, 2081, 4129] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1475
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1476
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1476
def ms1478 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4160]
theorem n1478 : Done ms1478 := by
  apply Done.branch 6 9 [576, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1470
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1477
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1477
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1477
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1477
def ms1479 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 516, 2056]
theorem n1479 : Done ms1479 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1479
def ms1480 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 516, 2088]
theorem n1480 : Done ms1480 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1480
def ms1481 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 516, 2184]
theorem n1481 : Done ms1481 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1481
def ms1482 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 516]
theorem n1482 : Done ms1482 := by
  apply Done.branch 3 11 [2056, 2088, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1479
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1480
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1481
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1481
def ms1483 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 644]
theorem n1483 : Done ms1483 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1483
def ms1484 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162, 513, 576]
theorem n1484 : Done ms1484 := by
  apply Done.branch 2 9 [516, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1482
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1483
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1483
def ms1485 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162, 513, 580]
theorem n1485 : Done ms1485 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1485
def ms1486 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162, 513]
theorem n1486 : Done ms1486 := by
  apply Done.branch 6 9 [576, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1484
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1485
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1485
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1485
def ms1487 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162, 641]
theorem n1487 : Done ms1487 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1487
def ms1488 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280, 4162]
theorem n1488 : Done ms1488 := by
  apply Done.branch 0 9 [513, 641, 769] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1486
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1487
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1487
def ms1489 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1280]
theorem n1489 : Done ms1489 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1478
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1488
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1488
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1488
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1488
def ms1490 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1282, 4352, 640]
theorem n1490 : Done ms1490 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1490
def ms1491 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1282, 4352, 641]
theorem n1491 : Done ms1491 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1491
def ms1492 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1282, 4352, 644]
theorem n1492 : Done ms1492 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1492
def ms1493 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1282, 4352]
theorem n1493 : Done ms1493 := by
  apply Done.branch 7 9 [640, 641, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1490
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1491
  · exact Done.rename 0xbca9678543201 (by decide +kernel) n1491
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1492
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1492
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1492
def ms1494 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1282, 4353]
theorem n1494 : Done ms1494 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1494
def ms1495 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1282, 4356]
theorem n1495 : Done ms1495 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1495
def ms1496 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112, 1282]
theorem n1496 : Done ms1496 := by
  apply Done.branch 8 12 [4352, 4353, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1493
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1494
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1495
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1495
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1495
def ms1497 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2112]
theorem n1497 : Done ms1497 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1489
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1496
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1496
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1496
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1496
def ms1498 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 576, 1280, 2176]
theorem n1498 : Done ms1498 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1498
def ms1499 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 576, 1280, 2177]
theorem n1499 : Done ms1499 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1499
def ms1500 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 576, 1280, 2180]
theorem n1500 : Done ms1500 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1500
def ms1501 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 576, 1280]
theorem n1501 : Done ms1501 := by
  apply Done.branch 7 11 [2176, 2177, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1498
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1499
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1500
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1500
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1500
def ms1502 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 576, 1282]
theorem n1502 : Done ms1502 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1502
def ms1503 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 576, 1284]
theorem n1503 : Done ms1503 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1503
def ms1504 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 576]
theorem n1504 : Done ms1504 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1501
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1502
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1503
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1503
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1503
def ms1505 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 580, 1032]
theorem n1505 : Done ms1505 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1505
def ms1506 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 580, 1064]
theorem n1506 : Done ms1506 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1506
def ms1507 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304, 580]
theorem n1507 : Done ms1507 := by
  apply Done.branch 3 10 [1032, 1064, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1505
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1506
  · exact Done.rename 0xc9ab576843120 (by decide +kernel) n1506
def ms1508 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2304]
theorem n1508 : Done ms1508 := by
  apply Done.branch 6 9 [576, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1504
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1507
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1507
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1507
def ms1509 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2305]
theorem n1509 : Done ms1509 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1509
def ms1510 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160, 2308]
theorem n1510 : Done ms1510 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1510
def ms1511 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4160]
theorem n1511 : Done ms1511 := by
  apply Done.branch 8 11 [2304, 2305, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1508
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1509
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1510
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1510
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1510
def ms1512 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4164, 33, 1280]
theorem n1512 : Done ms1512 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1512
def ms1513 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4164, 33, 1282]
theorem n1513 : Done ms1513 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1513
def ms1514 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4164, 33, 1288]
theorem n1514 : Done ms1514 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1514
def ms1515 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4164, 33]
theorem n1515 : Done ms1515 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1512
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1513
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n1513
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1514
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1514
def ms1516 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4164, 2081]
theorem n1516 : Done ms1516 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1516
def ms1517 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114, 4164]
theorem n1517 : Done ms1517 := by
  apply Done.branch 0 5 [33, 2081, 4129] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1515
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1516
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n1516
def ms1518 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152, 2114]
theorem n1518 : Done ms1518 := by
  apply Done.branch 6 12 [4160, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1511
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1517
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1517
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1517
def ms1519 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1152]
theorem n1519 : Done ms1519 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1497
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1518
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1518
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1518
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1518
def ms1520 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2304, 4128, 768]
theorem n1520 : Done ms1520 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1520
def ms1521 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2304, 4128, 769]
theorem n1521 : Done ms1521 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1521
def ms1522 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2304, 4128, 772]
theorem n1522 : Done ms1522 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1522
def ms1523 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2304, 4128]
theorem n1523 : Done ms1523 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1520
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1521
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n1521
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1522
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1522
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1522
def ms1524 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2304, 4129]
theorem n1524 : Done ms1524 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1524
def ms1525 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2304, 4132]
theorem n1525 : Done ms1525 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1525
def ms1526 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2304]
theorem n1526 : Done ms1526 := by
  apply Done.branch 5 12 [4128, 4129, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1523
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1524
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n1524
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1525
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1525
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1525
def ms1527 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2305, 2176, 1056]
theorem n1527 : Done ms1527 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1527
def ms1528 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2305, 2176, 1060]
theorem n1528 : Done ms1528 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1528
def ms1529 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2305, 2176]
theorem n1529 : Done ms1529 := by
  apply Done.branch 5 10 [1056, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1527
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1528
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1528
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1528
def ms1530 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2305, 2180]
theorem n1530 : Done ms1530 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1530
def ms1531 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2305]
theorem n1531 : Done ms1531 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1529
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1530
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1530
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1530
def ms1532 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154, 2308]
theorem n1532 : Done ms1532 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1532
def ms1533 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089, 1154]
theorem n1533 : Done ms1533 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1526
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1531
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n1531
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1532
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1532
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1532
def ms1534 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544, 1089]
theorem n1534 : Done ms1534 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1519
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1533
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1533
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1533
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1533
def ms1535 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 544]
theorem n1535 : Done ms1535 := by
  apply Done.branch 6 10 [1088, 1089, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1462
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1534
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1534
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1534
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1534
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1534
end EFLPairProofVijfVrij
