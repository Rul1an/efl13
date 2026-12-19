module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0026
public import EFL13.M33Three.PairProofVijfVrij.Part0027
public import EFL13.M33Three.WordsVijfVrij.Part0014
public import EFL13.M33Three.WordsVijfVrij.Part0015
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1792 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026, 1152, 4132]
theorem n1792 : Done ms1792 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1792
def ms1793 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026, 1152, 4136]
theorem n1793 : Done ms1793 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1793
def ms1794 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026, 1152]
theorem n1794 : Done ms1794 := by
  apply Done.branch 5 12 [4128, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1791
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1792
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1793
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1793
def ms1795 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026, 1156]
theorem n1795 : Done ms1795 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1795
def ms1796 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026, 1160]
theorem n1796 : Done ms1796 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1796
def ms1797 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1026]
theorem n1797 : Done ms1797 := by
  apply Done.branch 7 10 [1152, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1794
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1795
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1796
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n1796
def ms1798 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114, 1154]
theorem n1798 : Done ms1798 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1798
def ms1799 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516, 2114]
theorem n1799 : Done ms1799 := by
  apply Done.branch 1 10 [1026, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1797
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1798
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1798
def ms1800 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 516]
theorem n1800 : Done ms1800 := by
  apply Done.branch 1 11 [2050, 2114, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1787
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1799
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1799
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1799
def ms1801 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 580, 2088]
theorem n1801 : Done ms1801 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1801
def ms1802 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 580, 2184]
theorem n1802 : Done ms1802 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1802
def ms1803 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546, 580]
theorem n1803 : Done ms1803 := by
  apply Done.branch 3 11 [2056, 2088, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ab876541320 (by decide +kernel) n1767
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1801
  · exact Done.rename 0xcba9875643120 (by decide +kernel) n1801
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1802
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1802
def ms1804 : List Nat := [31, 480, 1536, 6656, 3072, 5121, 546]
theorem n1804 : Done ms1804 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1800
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1803
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1803
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1803
def ms1805 : List Nat := [31, 480, 1536, 6656, 3072, 5121]
theorem n1805 : Done ms1805 := by
  apply Done.branch 1 9 [514, 546, 578, 642, 770] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1769
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1804
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1804
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1804
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1804
def ms1806 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1088, 2304, 4224, 544]
theorem n1806 : Done ms1806 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1806
def ms1807 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1088, 2304, 4224, 545]
theorem n1807 : Done ms1807 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1807
def ms1808 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1088, 2304, 4224]
theorem n1808 : Done ms1808 := by
  apply Done.branch 5 9 [544, 545, 546, 548, 552, 560] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1806
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1807
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1807
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1807
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1807
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1807
def ms1809 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1088, 2304, 4225]
theorem n1809 : Done ms1809 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1809
def ms1810 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1088, 2304]
theorem n1810 : Done ms1810 := by
  apply Done.branch 7 12 [4224, 4225, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1808
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1809
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1809
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1809
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1809
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1809
def ms1811 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1088, 2305]
theorem n1811 : Done ms1811 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1811
def ms1812 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1088]
theorem n1812 : Done ms1812 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1810
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1811
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1811
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1811
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1811
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1811
def ms1813 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1089, 1152, 2112]
theorem n1813 : Done ms1813 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1813
def ms1814 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1089, 1152, 2114]
theorem n1814 : Done ms1814 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1814
def ms1815 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1089, 1152]
theorem n1815 : Done ms1815 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1813
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1814
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1814
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1814
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1814
def ms1816 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1089, 1154]
theorem n1816 : Done ms1816 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1816
def ms1817 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768, 1089]
theorem n1817 : Done ms1817 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1815
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1816
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1816
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1816
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1816
def ms1818 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 768]
theorem n1818 : Done ms1818 := by
  apply Done.branch 6 10 [1088, 1089, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1812
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1817
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1817
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1817
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1817
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1817
def ms1819 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 769, 1280, 640, 2304]
theorem n1819 : Done ms1819 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1819
def ms1820 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 769, 1280, 640, 2306]
theorem n1820 : Done ms1820 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1820
def ms1821 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 769, 1280, 640]
theorem n1821 : Done ms1821 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1819
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1820
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1820
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1820
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1820
def ms1822 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 769, 1280, 642]
theorem n1822 : Done ms1822 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1822
def ms1823 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 769, 1280]
theorem n1823 : Done ms1823 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1821
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1822
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1822
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1822
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1822
def ms1824 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 769, 1282]
theorem n1824 : Done ms1824 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1824
def ms1825 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176, 769]
theorem n1825 : Done ms1825 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1823
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1824
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1824
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1824
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1824
def ms1826 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2176]
theorem n1826 : Done ms1826 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1818
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1825
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1825
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1825
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1825
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1825
def ms1827 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2177, 2306, 1088]
theorem n1827 : Done ms1827 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1827
def ms1828 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2177, 2306, 1089]
theorem n1828 : Done ms1828 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1828
def ms1829 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2177, 2306, 1092]
theorem n1829 : Done ms1829 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1829
def ms1830 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2177, 2306]
theorem n1830 : Done ms1830 := by
  apply Done.branch 6 10 [1088, 1089, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1827
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1828
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n1828
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1829
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1829
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1829
def ms1831 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576, 2177]
theorem n1831 : Done ms1831 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ab687543210 (by decide +kernel) n1825
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1830
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1830
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1830
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1830
def ms1832 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 576]
theorem n1832 : Done ms1832 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1826
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1831
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1831
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1831
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1831
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1831
def ms1833 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 768, 1088, 4160, 2176]
theorem n1833 : Done ms1833 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1833
def ms1834 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 768, 1088, 4160, 2177]
theorem n1834 : Done ms1834 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1834
def ms1835 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 768, 1088, 4160, 2178]
theorem n1835 : Done ms1835 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1835
def ms1836 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 768, 1088, 4160]
theorem n1836 : Done ms1836 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1833
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1834
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1835
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1835
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1835
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1835
def ms1837 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 768, 1088, 4162]
theorem n1837 : Done ms1837 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1837
def ms1838 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 768, 1088]
theorem n1838 : Done ms1838 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1836
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1837
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1837
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1837
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1837
def ms1839 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 768, 1090]
theorem n1839 : Done ms1839 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1839
def ms1840 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 768]
theorem n1840 : Done ms1840 := by
  apply Done.branch 6 10 [1088, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1838
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1839
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1839
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1839
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1839
def ms1841 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 770, 2304]
theorem n1841 : Done ms1841 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1841
def ms1842 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 770, 2305]
theorem n1842 : Done ms1842 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1842
def ms1843 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 770, 2308]
theorem n1843 : Done ms1843 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1843
def ms1844 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112, 770]
theorem n1844 : Done ms1844 := by
  apply Done.branch 8 11 [2304, 2305, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1841
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1842
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1843
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1843
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1843
def ms1845 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2112]
theorem n1845 : Done ms1845 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1840
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1844
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1844
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1844
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1844
def ms1846 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2114, 1088]
theorem n1846 : Done ms1846 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1846
def ms1847 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2114, 1092]
theorem n1847 : Done ms1847 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1847
def ms1848 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640, 2114]
theorem n1848 : Done ms1848 := by
  apply Done.branch 6 10 [1088, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1846
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1847
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1847
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1847
def ms1849 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 640]
theorem n1849 : Done ms1849 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1845
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1848
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1848
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1848
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1848
def ms1850 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 642, 2305]
theorem n1850 : Done ms1850 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1850
def ms1851 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 642, 2308]
theorem n1851 : Done ms1851 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1851
def ms1852 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577, 642]
theorem n1852 : Done ms1852 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ab687543210 (by decide +kernel) n1830
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1850
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n1850
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1851
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1851
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1851
def ms1853 : List Nat := [31, 480, 1536, 6656, 3072, 5152, 577]
theorem n1853 : Done ms1853 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1849
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1852
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1852
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1852
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1852
def ms1854 : List Nat := [31, 480, 1536, 6656, 3072, 5152]
theorem n1854 : Done ms1854 := by
  apply Done.branch 6 9 [576, 577, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1832
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1853
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1853
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1853
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1853
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1853
def ms1855 : List Nat := [31, 480, 1536, 6656, 3072]
theorem n1855 : Done ms1855 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1715
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1805
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1805
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1805
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1805
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1805
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1854
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1854
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1854
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1854
end EFLPairProofVijfVrij
