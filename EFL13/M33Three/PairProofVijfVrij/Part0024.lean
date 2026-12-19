module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0022
public import EFL13.M33Three.WordsVijfVrij.Part0012
public import EFL13.M33Three.WordsVijfVrij.Part0013
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1536 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 768, 4128, 1089]
theorem n1536 : Done ms1536 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1536
def ms1537 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 768, 4128, 1090]
theorem n1537 : Done ms1537 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1537
def ms1538 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 768, 4128]
theorem n1538 : Done ms1538 := by
  apply Done.branch 6 10 [1088, 1089, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9cab586743210 (by decide +kernel) n1430
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1536
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1537
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1537
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1537
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1537
def ms1539 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 768, 4130, 4097, 4160]
theorem n1539 : Done ms1539 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1539
def ms1540 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 768, 4130, 4097, 4164]
theorem n1540 : Done ms1540 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1540
def ms1541 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 768, 4130, 4097]
theorem n1541 : Done ms1541 := by
  apply Done.branch 6 12 [4160, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1539
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1540
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1540
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1540
def ms1542 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 768, 4130, 4161]
theorem n1542 : Done ms1542 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1542
def ms1543 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 768, 4130]
theorem n1543 : Done ms1543 := by
  apply Done.branch 0 12 [4097, 4161, 4225] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1541
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1542
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1542
def ms1544 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 768]
theorem n1544 : Done ms1544 := by
  apply Done.branch 5 12 [4128, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1538
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1543
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1543
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1543
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1543
def ms1545 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 770, 1026, 4097, 2050]
theorem n1545 : Done ms1545 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1545
def ms1546 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 770, 1026, 4097, 2114]
theorem n1546 : Done ms1546 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1546
def ms1547 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 770, 1026, 4097]
theorem n1547 : Done ms1547 := by
  apply Done.branch 1 11 [2050, 2114, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1545
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1546
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1546
def ms1548 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 770, 1026, 4161]
theorem n1548 : Done ms1548 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1548
def ms1549 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 770, 1026]
theorem n1549 : Done ms1549 := by
  apply Done.branch 0 12 [4097, 4161, 4225] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1547
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1548
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1548
def ms1550 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 770, 1090]
theorem n1550 : Done ms1550 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1550
def ms1551 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352, 770]
theorem n1551 : Done ms1551 := by
  apply Done.branch 1 10 [1026, 1090, 1154] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1549
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1550
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1550
def ms1552 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4352]
theorem n1552 : Done ms1552 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1544
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1551
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1551
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1551
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1551
def ms1553 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4353, 1280, 4160]
theorem n1553 : Done ms1553 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1553
def ms1554 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4353, 1280, 4162]
theorem n1554 : Done ms1554 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1554
def ms1555 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4353, 1280]
theorem n1555 : Done ms1555 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1553
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1554
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1554
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1554
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1554
def ms1556 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4353, 1282]
theorem n1556 : Done ms1556 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1556
def ms1557 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4353]
theorem n1557 : Done ms1557 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1555
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1556
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1556
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1556
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1556
def ms1558 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4354, 768, 4128, 1026]
theorem n1558 : Done ms1558 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1558
def ms1559 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4354, 768, 4128, 1090]
theorem n1559 : Done ms1559 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1559
def ms1560 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4354, 768, 4128]
theorem n1560 : Done ms1560 := by
  apply Done.branch 1 10 [1026, 1090, 1154] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1558
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1559
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1559
def ms1561 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4354, 768, 4132]
theorem n1561 : Done ms1561 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1561
def ms1562 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4354, 768]
theorem n1562 : Done ms1562 := by
  apply Done.branch 5 12 [4128, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1560
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1561
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1561
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1561
def ms1563 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4354, 772]
theorem n1563 : Done ms1563 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1563
def ms1564 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080, 4354]
theorem n1564 : Done ms1564 := by
  apply Done.branch 8 9 [768, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1562
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1563
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1563
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1563
def ms1565 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2080]
theorem n1565 : Done ms1565 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1552
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1557
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1564
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1564
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1564
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1564
def ms1566 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128, 2304, 2049, 2112, 2176]
theorem n1566 : Done ms1566 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1566
def ms1567 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128, 2304, 2049, 2112, 2180]
theorem n1567 : Done ms1567 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1567
def ms1568 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128, 2304, 2049, 2112]
theorem n1568 : Done ms1568 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1566
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1567
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1567
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1567
def ms1569 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128, 2304, 2049, 2116]
theorem n1569 : Done ms1569 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1569
def ms1570 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128, 2304, 2049]
theorem n1570 : Done ms1570 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1568
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1569
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1569
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1569
def ms1571 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128, 2304, 2113]
theorem n1571 : Done ms1571 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1571
def ms1572 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128, 2304]
theorem n1572 : Done ms1572 := by
  apply Done.branch 0 11 [2049, 2113, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1570
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1571
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1571
def ms1573 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128, 2305]
theorem n1573 : Done ms1573 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1573
def ms1574 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128, 2308]
theorem n1574 : Done ms1574 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1574
def ms1575 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4128]
theorem n1575 : Done ms1575 := by
  apply Done.branch 8 11 [2304, 2305, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1572
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1573
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1574
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1574
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1574
def ms1576 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4132, 1032, 72, 136]
theorem n1576 : Done ms1576 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1576
def ms1577 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4132, 1032, 72, 2184]
theorem n1577 : Done ms1577 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1577
def ms1578 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4132, 1032, 72]
theorem n1578 : Done ms1578 := by
  apply Done.branch 3 7 [136, 2184, 4232] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1576
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1577
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n1577
def ms1579 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4132, 1032, 2120]
theorem n1579 : Done ms1579 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1579
def ms1580 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4132, 1032]
theorem n1580 : Done ms1580 := by
  apply Done.branch 3 6 [72, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1578
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1579
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n1579
def ms1581 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4132, 1096]
theorem n1581 : Done ms1581 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1581
def ms1582 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4132, 1288]
theorem n1582 : Done ms1582 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1582
def ms1583 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082, 4132]
theorem n1583 : Done ms1583 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1580
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1581
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1581
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1582
def ms1584 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640, 2082]
theorem n1584 : Done ms1584 := by
  apply Done.branch 5 12 [4128, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1575
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1583
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1583
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1583
def ms1585 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 640]
theorem n1585 : Done ms1585 := by
  apply Done.branch 5 11 [2080, 2082, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1565
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1584
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1584
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1584
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1584
def ms1586 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1088, 2176]
theorem n1586 : Done ms1586 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1586
def ms1587 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1088, 2177]
theorem n1587 : Done ms1587 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1587
def ms1588 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1088, 2180]
theorem n1588 : Done ms1588 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1588
def ms1589 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1088]
theorem n1589 : Done ms1589 := by
  apply Done.branch 7 11 [2176, 2177, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1586
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1587
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1588
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1588
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1588
def ms1590 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1089]
theorem n1590 : Done ms1590 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1590
def ms1591 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1092]
theorem n1591 : Done ms1591 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1591
def ms1592 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48]
theorem n1592 : Done ms1592 := by
  apply Done.branch 6 10 [1088, 1089, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1589
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1590
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1591
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1591
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1591
def ms1593 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 2096]
theorem n1593 : Done ms1593 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1593
def ms1594 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258]
theorem n1594 : Done ms1594 := by
  apply Done.branch 4 5 [48, 2096, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1592
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1593
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1593
def ms1595 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 2306]
theorem n1595 : Done ms1595 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1595
def ms1596 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 40]
theorem n1596 : Done ms1596 := by
  apply Done.branch 1 8 [258, 2306, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1594
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1595
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1595
def ms1597 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66, 2088]
theorem n1597 : Done ms1597 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1597
def ms1598 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 66]
theorem n1598 : Done ms1598 := by
  apply Done.branch 3 5 [40, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1596
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1597
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1597
def ms1599 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080]
theorem n1599 : Done ms1599 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1599
end EFLPairProofVijfVrij
