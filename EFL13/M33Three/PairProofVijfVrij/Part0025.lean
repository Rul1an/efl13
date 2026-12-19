module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0024
public import EFL13.M33Three.WordsVijfVrij.Part0013
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1600 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2088]
theorem n1600 : Done ms1600 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1600
def ms1601 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026, 2114]
theorem n1601 : Done ms1601 := by
  apply Done.branch 5 11 [2080, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1599
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1600
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1600
def ms1602 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1026]
theorem n1602 : Done ms1602 := by
  apply Done.branch 1 6 [66, 2114, 4162] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1598
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1601
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1601
def ms1603 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1090, 72]
theorem n1603 : Done ms1603 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1603
def ms1604 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1090, 2120]
theorem n1604 : Done ms1604 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1604
def ms1605 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36, 1090]
theorem n1605 : Done ms1605 := by
  apply Done.branch 3 6 [72, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1603
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1604
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1604
def ms1606 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 36]
theorem n1606 : Done ms1606 := by
  apply Done.branch 1 10 [1026, 1090, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1602
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1605
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n1605
def ms1607 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 2084, 1026, 2050, 4097]
theorem n1607 : Done ms1607 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1607
def ms1608 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 2084, 1026, 2050, 4161]
theorem n1608 : Done ms1608 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1608
def ms1609 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 2084, 1026, 2050, 4225]
theorem n1609 : Done ms1609 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1609
def ms1610 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 2084, 1026, 2050]
theorem n1610 : Done ms1610 := by
  apply Done.branch 0 12 [4097, 4161, 4353, 4225] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1607
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1608
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n1608
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1609
def ms1611 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 2084, 1026, 2114]
theorem n1611 : Done ms1611 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1611
def ms1612 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 2084, 1026]
theorem n1612 : Done ms1612 := by
  apply Done.branch 1 11 [2050, 2114, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1610
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1611
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n1611
def ms1613 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 2084, 1090]
theorem n1613 : Done ms1613 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1613
def ms1614 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768, 2084]
theorem n1614 : Done ms1614 := by
  apply Done.branch 1 10 [1026, 1090, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1612
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1613
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n1613
def ms1615 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 768]
theorem n1615 : Done ms1615 := by
  apply Done.branch 2 5 [36, 2084, 4132] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1606
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1614
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1614
def ms1616 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 772, 40, 80, 1040]
theorem n1616 : Done ms1616 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1616
def ms1617 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 772, 40, 80, 1168]
theorem n1617 : Done ms1617 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1617
def ms1618 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 772, 40, 80]
theorem n1618 : Done ms1618 := by
  apply Done.branch 4 10 [1040, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1616
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1617
  · exact Done.rename 0xcba9786543120 (by decide +kernel) n1617
def ms1619 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 772, 40, 1104]
theorem n1619 : Done ms1619 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1619
def ms1620 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 772, 40, 2128]
theorem n1620 : Done ms1620 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1620
def ms1621 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 772, 40]
theorem n1621 : Done ms1621 := by
  apply Done.branch 4 6 [80, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1618
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1619
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1620
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1620
def ms1622 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 772, 2088]
theorem n1622 : Done ms1622 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1622
def ms1623 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642, 772]
theorem n1623 : Done ms1623 := by
  apply Done.branch 3 5 [40, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1621
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1622
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1622
def ms1624 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056, 642]
theorem n1624 : Done ms1624 := by
  apply Done.branch 8 9 [768, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1615
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1623
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1623
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1623
def ms1625 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1056]
theorem n1625 : Done ms1625 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1585
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1624
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1624
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1624
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1624
def ms1626 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1088, 2176]
theorem n1626 : Done ms1626 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1626
def ms1627 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1088, 2177]
theorem n1627 : Done ms1627 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1627
def ms1628 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1088, 2180]
theorem n1628 : Done ms1628 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1628
def ms1629 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1088]
theorem n1629 : Done ms1629 := by
  apply Done.branch 7 11 [2176, 2177, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1626
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1627
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1628
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1628
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1628
def ms1630 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1089]
theorem n1630 : Done ms1630 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1630
def ms1631 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1092]
theorem n1631 : Done ms1631 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1631
def ms1632 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528]
theorem n1632 : Done ms1632 := by
  apply Done.branch 6 10 [1088, 1089, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1629
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1630
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1631
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1631
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1631
def ms1633 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 656]
theorem n1633 : Done ms1633 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1633
def ms1634 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098]
theorem n1634 : Done ms1634 := by
  apply Done.branch 4 9 [528, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1632
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1633
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1633
def ms1635 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4226]
theorem n1635 : Done ms1635 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1635
def ms1636 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520]
theorem n1636 : Done ms1636 := by
  apply Done.branch 1 12 [4098, 4226, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1634
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1635
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1635
def ms1637 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 130, 4098]
theorem n1637 : Done ms1637 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1637
def ms1638 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 130, 4354]
theorem n1638 : Done ms1638 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1638
def ms1639 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 130]
theorem n1639 : Done ms1639 := by
  apply Done.branch 1 12 [4098, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1637
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1638
def ms1640 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 4226]
theorem n1640 : Done ms1640 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1640
def ms1641 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648]
theorem n1641 : Done ms1641 := by
  apply Done.branch 1 7 [130, 4226] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1639
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1640
def ms1642 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2050]
theorem n1642 : Done ms1642 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1636
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1641
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1641
def ms1643 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2178, 640]
theorem n1643 : Done ms1643 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1643
def ms1644 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2178, 648]
theorem n1644 : Done ms1644 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1644
def ms1645 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516, 2178]
theorem n1645 : Done ms1645 := by
  apply Done.branch 7 9 [640, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1643
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1644
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1644
def ms1646 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 516]
theorem n1646 : Done ms1646 := by
  apply Done.branch 1 11 [2050, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1642
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1645
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1645
def ms1647 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 644, 130, 257]
theorem n1647 : Done ms1647 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1647
def ms1648 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 644, 130, 1281]
theorem n1648 : Done ms1648 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1648
def ms1649 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 644, 130, 2305]
theorem n1649 : Done ms1649 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1649
def ms1650 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 644, 130]
theorem n1650 : Done ms1650 := by
  apply Done.branch 0 8 [257, 1281, 2305, 4353] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1647
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1648
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1649
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1649
def ms1651 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 644, 2178]
theorem n1651 : Done ms1651 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1651
def ms1652 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66, 644]
theorem n1652 : Done ms1652 := by
  apply Done.branch 1 7 [130, 2178, 4226] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1650
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1651
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1651
def ms1653 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 66]
theorem n1653 : Done ms1653 := by
  apply Done.branch 2 9 [516, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1646
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1652
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1652
def ms1654 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 2114, 516, 2056, 528]
theorem n1654 : Done ms1654 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1654
def ms1655 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 2114, 516, 2056, 656]
theorem n1655 : Done ms1655 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1655
def ms1656 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 2114, 516, 2056]
theorem n1656 : Done ms1656 := by
  apply Done.branch 4 9 [528, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1654
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1655
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1655
def ms1657 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 2114, 516, 2184]
theorem n1657 : Done ms1657 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1657
def ms1658 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 2114, 516]
theorem n1658 : Done ms1658 := by
  apply Done.branch 3 11 [2056, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1656
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1657
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1657
def ms1659 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 2114, 644]
theorem n1659 : Done ms1659 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1659
def ms1660 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128, 2114]
theorem n1660 : Done ms1660 := by
  apply Done.branch 2 9 [516, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1658
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1659
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1659
def ms1661 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4128]
theorem n1661 : Done ms1661 := by
  apply Done.branch 1 6 [66, 2114, 4162] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1653
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1660
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1660
def ms1662 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 520, 2064, 514, 1025]
theorem n1662 : Done ms1662 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1662
def ms1663 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 520, 2064, 514, 1089]
theorem n1663 : Done ms1663 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1663
end EFLPairProofVijfVrij
