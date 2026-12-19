module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0022
public import EFL13.M33Three.PairProofVijfVrij.Part0023
public import EFL13.M33Three.PairProofVijfVrij.Part0025
public import EFL13.M33Three.WordsVijfVrij.Part0013
public import EFL13.M33Three.WordsVijfVrij.Part0014
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1664 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 520, 2064, 514, 1153]
theorem n1664 : Done ms1664 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1664
def ms1665 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 520, 2064, 514]
theorem n1665 : Done ms1665 := by
  apply Done.branch 0 10 [1025, 1089, 1153, 1281] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1662
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1663
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1664
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1664
def ms1666 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 520, 2064, 642]
theorem n1666 : Done ms1666 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1666
def ms1667 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 520, 2064]
theorem n1667 : Done ms1667 := by
  apply Done.branch 1 9 [514, 642, 770] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1665
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1666
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1666
def ms1668 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 520, 2128]
theorem n1668 : Done ms1668 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1668
def ms1669 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 520, 2192]
theorem n1669 : Done ms1669 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1669
def ms1670 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 520]
theorem n1670 : Done ms1670 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1667
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1668
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1669
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1669
def ms1671 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132, 648]
theorem n1671 : Done ms1671 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1671
def ms1672 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080, 4132]
theorem n1672 : Done ms1672 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1670
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1671
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1671
def ms1673 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2080]
theorem n1673 : Done ms1673 := by
  apply Done.branch 5 12 [4128, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1661
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1672
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1672
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1672
def ms1674 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 520, 528, 4097, 1032]
theorem n1674 : Done ms1674 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1674
def ms1675 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 520, 528, 4097, 1096]
theorem n1675 : Done ms1675 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1675
def ms1676 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 520, 528, 4097, 1160]
theorem n1676 : Done ms1676 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1676
def ms1677 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 520, 528, 4097]
theorem n1677 : Done ms1677 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1674
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1675
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1676
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1676
def ms1678 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 520, 528, 4161]
theorem n1678 : Done ms1678 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1678
def ms1679 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 520, 528, 4225]
theorem n1679 : Done ms1679 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1679
def ms1680 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 520, 528]
theorem n1680 : Done ms1680 := by
  apply Done.branch 0 12 [4097, 4161, 4225, 4353] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1677
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1678
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1679
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1679
def ms1681 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 520, 656]
theorem n1681 : Done ms1681 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1681
def ms1682 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 520]
theorem n1682 : Done ms1682 := by
  apply Done.branch 4 9 [528, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1680
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1681
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1681
def ms1683 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084, 648]
theorem n1683 : Done ms1683 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1683
def ms1684 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058, 2084]
theorem n1684 : Done ms1684 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1682
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1683
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1683
def ms1685 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576, 1058]
theorem n1685 : Done ms1685 := by
  apply Done.branch 5 11 [2080, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1673
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1684
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1684
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1684
def ms1686 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 576]
theorem n1686 : Done ms1686 := by
  apply Done.branch 5 10 [1056, 1058, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1625
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1685
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1685
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1685
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1685
def ms1687 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1152, 2305, 2112, 640]
theorem n1687 : Done ms1687 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1687
def ms1688 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1152, 2305, 2112, 644]
theorem n1688 : Done ms1688 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1688
def ms1689 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1152, 2305, 2112]
theorem n1689 : Done ms1689 := by
  apply Done.branch 7 9 [640, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1687
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1688
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1688
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1688
def ms1690 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1152, 2305, 2116]
theorem n1690 : Done ms1690 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1690
def ms1691 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1152, 2305]
theorem n1691 : Done ms1691 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1689
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1690
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1690
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1690
def ms1692 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1152, 2308, 4353]
theorem n1692 : Done ms1692 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1692
def ms1693 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1152, 2308, 4360]
theorem n1693 : Done ms1693 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1693
def ms1694 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1152, 2308]
theorem n1694 : Done ms1694 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9cab568743210 (by decide +kernel) n1459
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1692
  · exact Done.rename 0xcba9875643201 (by decide +kernel) n1692
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1693
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1693
def ms1695 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1152]
theorem n1695 : Done ms1695 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ab568743210 (by decide +kernel) n1460
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1691
  · exact Done.rename 0xcba9875643201 (by decide +kernel) n1691
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1694
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1694
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1694
def ms1696 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 768, 1088, 68, 72]
theorem n1696 : Done ms1696 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1696
def ms1697 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 768, 1088, 68, 2120]
theorem n1697 : Done ms1697 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1697
def ms1698 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 768, 1088, 68]
theorem n1698 : Done ms1698 := by
  apply Done.branch 3 6 [72, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1696
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1697
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1697
def ms1699 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 768, 1088, 2116]
theorem n1699 : Done ms1699 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1699
def ms1700 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 768, 1088]
theorem n1700 : Done ms1700 := by
  apply Done.branch 2 6 [68, 2116, 4164] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1698
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1699
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1699
def ms1701 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 768, 1092]
theorem n1701 : Done ms1701 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1701
def ms1702 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 768]
theorem n1702 : Done ms1702 := by
  apply Done.branch 6 10 [1088, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1700
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1701
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1701
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1701
def ms1703 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 772, 2080]
theorem n1703 : Done ms1703 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1703
def ms1704 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 772, 2082]
theorem n1704 : Done ms1704 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1704
def ms1705 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 772, 2088]
theorem n1705 : Done ms1705 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1705
def ms1706 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153, 772]
theorem n1706 : Done ms1706 := by
  apply Done.branch 5 11 [2080, 2082, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1703
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1704
  · exact Done.rename 0xcba9678543120 (by decide +kernel) n1704
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1705
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1705
def ms1707 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1153]
theorem n1707 : Done ms1707 := by
  apply Done.branch 8 9 [768, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1702
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1706
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1706
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1706
def ms1708 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1156, 2304]
theorem n1708 : Done ms1708 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1708
def ms1709 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1156, 2305]
theorem n1709 : Done ms1709 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1709
def ms1710 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1156, 2308]
theorem n1710 : Done ms1710 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1710
def ms1711 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1156, 2312]
theorem n1711 : Done ms1711 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1711
def ms1712 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578, 1156]
theorem n1712 : Done ms1712 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1708
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1709
  · exact Done.rename 0xcba9875643201 (by decide +kernel) n1709
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1710
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1711
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1711
def ms1713 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545, 578]
theorem n1713 : Done ms1713 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1695
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1707
  · exact Done.rename 0xcba9875643201 (by decide +kernel) n1707
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1712
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1712
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1712
def ms1714 : List Nat := [31, 480, 1536, 6656, 3072, 5120, 545]
theorem n1714 : Done ms1714 := by
  apply Done.branch 6 9 [576, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1686
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1713
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1713
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1713
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1713
def ms1715 : List Nat := [31, 480, 1536, 6656, 3072, 5120]
theorem n1715 : Done ms1715 := by
  apply Done.branch 5 9 [544, 545, 546, 548, 552, 560] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1535
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1714
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1714
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1714
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1714
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1714
def ms1716 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2050, 4100, 528, 1032]
theorem n1716 : Done ms1716 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1716
def ms1717 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2050, 4100, 528, 1064]
theorem n1717 : Done ms1717 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1717
def ms1718 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2050, 4100, 528]
theorem n1718 : Done ms1718 := by
  apply Done.branch 3 10 [1032, 1064, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1716
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1717
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1717
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1717
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1717
def ms1719 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2050, 4100, 560]
theorem n1719 : Done ms1719 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1719
def ms1720 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2050, 4100]
theorem n1720 : Done ms1720 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1718
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1719
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1719
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1719
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1719
def ms1721 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2050, 4132, 4104]
theorem n1721 : Done ms1721 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1721
def ms1722 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2050, 4132, 4168]
theorem n1722 : Done ms1722 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1722
def ms1723 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2050, 4132]
theorem n1723 : Done ms1723 := by
  apply Done.branch 3 12 [4104, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1721
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1722
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1722
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1722
def ms1724 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2050]
theorem n1724 : Done ms1724 := by
  apply Done.branch 2 12 [4100, 4132, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1720
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1723
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1723
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1723
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1723
def ms1725 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2082, 2056, 4098, 2064]
theorem n1725 : Done ms1725 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1725
def ms1726 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2082, 2056, 4098, 2128]
theorem n1726 : Done ms1726 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1726
def ms1727 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2082, 2056, 4098]
theorem n1727 : Done ms1727 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1725
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1726
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1726
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1726
end EFLPairProofVijfVrij
