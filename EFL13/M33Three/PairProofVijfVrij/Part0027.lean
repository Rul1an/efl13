module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0026
public import EFL13.M33Three.WordsVijfVrij.Part0014
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1728 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2082, 2056, 4162]
theorem n1728 : Done ms1728 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1728
def ms1729 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2082, 2056]
theorem n1729 : Done ms1729 := by
  apply Done.branch 1 12 [4098, 4162, 4226, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1727
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1728
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1728
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1728
def ms1730 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2082, 2120]
theorem n1730 : Done ms1730 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1730
def ms1731 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040, 2082]
theorem n1731 : Done ms1731 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1729
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1730
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1730
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1730
def ms1732 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1040]
theorem n1732 : Done ms1732 := by
  apply Done.branch 1 11 [2050, 2082, 2114, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1724
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1731
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1731
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1731
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1731
def ms1733 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1072, 2064, 1026, 4112]
theorem n1733 : Done ms1733 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1733
def ms1734 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1072, 2064, 1026, 4176]
theorem n1734 : Done ms1734 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1734
def ms1735 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1072, 2064, 1026]
theorem n1735 : Done ms1735 := by
  apply Done.branch 4 12 [4112, 4176, 4240, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1733
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1734
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1734
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1734
def ms1736 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1072, 2064, 1090]
theorem n1736 : Done ms1736 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1736
def ms1737 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1072, 2064]
theorem n1737 : Done ms1737 := by
  apply Done.branch 1 10 [1026, 1090, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1735
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1736
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1736
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1736
def ms1738 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1072, 2128]
theorem n1738 : Done ms1738 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1738
def ms1739 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520, 1072]
theorem n1739 : Done ms1739 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1737
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1738
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1738
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1738
def ms1740 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 520]
theorem n1740 : Done ms1740 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1732
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1739
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1739
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1739
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1739
def ms1741 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032, 2056, 516, 4104, 1026]
theorem n1741 : Done ms1741 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1741
def ms1742 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032, 2056, 516, 4104, 1058]
theorem n1742 : Done ms1742 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1742
def ms1743 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032, 2056, 516, 4104, 1090]
theorem n1743 : Done ms1743 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1743
def ms1744 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032, 2056, 516, 4104]
theorem n1744 : Done ms1744 := by
  apply Done.branch 1 10 [1026, 1058, 1090, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1741
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1742
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1743
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1743
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1743
def ms1745 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032, 2056, 516, 4168]
theorem n1745 : Done ms1745 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1745
def ms1746 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032, 2056, 516]
theorem n1746 : Done ms1746 := by
  apply Done.branch 3 12 [4104, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1744
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1745
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1745
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1745
def ms1747 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032, 2056, 580]
theorem n1747 : Done ms1747 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1747
def ms1748 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032, 2056]
theorem n1748 : Done ms1748 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1746
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1747
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1747
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1747
def ms1749 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032, 2120]
theorem n1749 : Done ms1749 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1749
def ms1750 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1032]
theorem n1750 : Done ms1750 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1748
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1749
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1749
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1749
def ms1751 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1096, 2056]
theorem n1751 : Done ms1751 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1751
def ms1752 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1096, 2184]
theorem n1752 : Done ms1752 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1752
def ms1753 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528, 1096]
theorem n1753 : Done ms1753 := by
  apply Done.branch 3 11 [2056, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1751
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1752
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1752
def ms1754 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 528]
theorem n1754 : Done ms1754 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1750
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1753
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1753
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1753
def ms1755 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 592, 1026]
theorem n1755 : Done ms1755 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1755
def ms1756 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 592, 1058]
theorem n1756 : Done ms1756 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1756
def ms1757 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 592, 1154]
theorem n1757 : Done ms1757 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1757
def ms1758 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552, 592]
theorem n1758 : Done ms1758 := by
  apply Done.branch 1 10 [1026, 1058, 1090, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1755
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1756
  · exact Done.rename 0xcba9875634210 (by decide +kernel) n1756
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1757
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1757
def ms1759 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052, 552]
theorem n1759 : Done ms1759 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1754
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1758
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1758
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1758
def ms1760 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2052]
theorem n1760 : Done ms1760 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1740
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1759
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1759
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1759
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1759
def ms1761 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2084, 2120, 528, 1152]
theorem n1761 : Done ms1761 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1761
def ms1762 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2084, 2120, 528, 1154]
theorem n1762 : Done ms1762 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1762
def ms1763 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2084, 2120, 528, 1156]
theorem n1763 : Done ms1763 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1763
def ms1764 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2084, 2120, 528]
theorem n1764 : Done ms1764 := by
  apply Done.branch 7 10 [1152, 1154, 1168, 1156, 1160] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1761
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1762
  · exact Done.rename 0xcba9876513240 (by decide +kernel) n1762
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1763
  · exact Done.rename 0xcba9875642310 (by decide +kernel) n1763
def ms1765 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2084, 2120, 560]
theorem n1765 : Done ms1765 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1765
def ms1766 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2084, 2120, 656]
theorem n1766 : Done ms1766 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1766
def ms1767 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2084, 2120]
theorem n1767 : Done ms1767 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1764
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1765
  · exact Done.rename 0xcba9875642310 (by decide +kernel) n1765
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1766
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1766
def ms1768 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514, 2084]
theorem n1768 : Done ms1768 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ab876541320 (by decide +kernel) n1759
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1767
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1767
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1767
def ms1769 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 514]
theorem n1769 : Done ms1769 := by
  apply Done.branch 2 11 [2052, 2084, 2116, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1760
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1768
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1768
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1768
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1768
def ms1770 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 528, 1056, 1028, 1032]
theorem n1770 : Done ms1770 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1770
def ms1771 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 528, 1056, 1028, 1096]
theorem n1771 : Done ms1771 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1771
def ms1772 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 528, 1056, 1028]
theorem n1772 : Done ms1772 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1770
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1771
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1771
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1771
def ms1773 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 528, 1056, 1092]
theorem n1773 : Done ms1773 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1773
def ms1774 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 528, 1056]
theorem n1774 : Done ms1774 := by
  apply Done.branch 2 10 [1028, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1772
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1773
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1773
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1773
def ms1775 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 528, 1060]
theorem n1775 : Done ms1775 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1775
def ms1776 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 528]
theorem n1776 : Done ms1776 := by
  apply Done.branch 5 10 [1056, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1774
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1775
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1775
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1775
def ms1777 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 592, 2064, 1028]
theorem n1777 : Done ms1777 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1777
def ms1778 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 592, 2064, 1060]
theorem n1778 : Done ms1778 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1778
def ms1779 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 592, 2064, 1156]
theorem n1779 : Done ms1779 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1779
def ms1780 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 592, 2064]
theorem n1780 : Done ms1780 := by
  apply Done.branch 2 10 [1028, 1060, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1777
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1778
  · exact Done.rename 0xcba9875613240 (by decide +kernel) n1778
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1779
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1779
def ms1781 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 592, 2096]
theorem n1781 : Done ms1781 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1781
def ms1782 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 592, 2192]
theorem n1782 : Done ms1782 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1782
def ms1783 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520, 592]
theorem n1783 : Done ms1783 := by
  apply Done.branch 4 11 [2064, 2096, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1780
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1781
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1782
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1782
def ms1784 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 520]
theorem n1784 : Done ms1784 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1776
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1783
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1783
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1783
def ms1785 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 584, 656]
theorem n1785 : Done ms1785 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1785
def ms1786 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050, 584]
theorem n1786 : Done ms1786 := by
  apply Done.branch 4 9 [528, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1783
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1785
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1785
def ms1787 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2050]
theorem n1787 : Done ms1787 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1784
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1786
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1786
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1786
def ms1788 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026, 1152, 4128, 1280]
theorem n1788 : Done ms1788 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1788
def ms1789 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026, 1152, 4128, 1284]
theorem n1789 : Done ms1789 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1789
def ms1790 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026, 1152, 4128, 1288]
theorem n1790 : Done ms1790 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1790
def ms1791 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026, 1152, 4128]
theorem n1791 : Done ms1791 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1788
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1789
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1790
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1790
end EFLPairProofVijfVrij
