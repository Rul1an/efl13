module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0015
public import EFL13.M33Three.PairProofVijfVrij.Part0016
public import EFL13.M33Three.PairProofVijfVrij.Part0018
public import EFL13.M33Three.PairProofVijfVrij.Part0019
public import EFL13.M33Three.PairProofVijfVrij.Part0020
public import EFL13.M33Three.PairProofVijfVrij.Part0021
public import EFL13.M33Three.PairProofVijfVrij.Part0028
public import EFL13.M33Three.WordsVijfVrij.Part0015
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms1856 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2064, 4100, 528, 1032]
theorem n1856 : Done ms1856 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1856
def ms1857 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2064, 4100, 528, 1064]
theorem n1857 : Done ms1857 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1857
def ms1858 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2064, 4100, 528]
theorem n1858 : Done ms1858 := by
  apply Done.branch 3 10 [1032, 1064, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1856
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1857
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1857
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1857
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1857
def ms1859 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2064, 4100, 560]
theorem n1859 : Done ms1859 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1859
def ms1860 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2064, 4100]
theorem n1860 : Done ms1860 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1858
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1859
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1859
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1859
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1859
def ms1861 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2064, 4132]
theorem n1861 : Done ms1861 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1861
def ms1862 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2064]
theorem n1862 : Done ms1862 := by
  apply Done.branch 2 12 [4100, 4132, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1860
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1861
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1861
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1861
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1861
def ms1863 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2096, 4112]
theorem n1863 : Done ms1863 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1863
def ms1864 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2096, 4176]
theorem n1864 : Done ms1864 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1864
def ms1865 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520, 2096]
theorem n1865 : Done ms1865 := by
  apply Done.branch 4 12 [4112, 4176, 4240, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1863
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1864
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1864
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1864
def ms1866 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 520]
theorem n1866 : Done ms1866 := by
  apply Done.branch 4 11 [2064, 2096, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1862
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1865
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1865
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1865
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1865
def ms1867 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 552, 528, 2056]
theorem n1867 : Done ms1867 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1867
def ms1868 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 552, 528, 2120]
theorem n1868 : Done ms1868 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1868
def ms1869 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 552, 528]
theorem n1869 : Done ms1869 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1867
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1868
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1868
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1868
def ms1870 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 552, 592]
theorem n1870 : Done ms1870 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1870
def ms1871 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516, 552]
theorem n1871 : Done ms1871 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1869
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1870
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1870
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1870
def ms1872 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 516]
theorem n1872 : Done ms1872 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1866
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1871
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1871
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1871
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1871
def ms1873 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 548, 584]
theorem n1873 : Done ms1873 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1873
def ms1874 : List Nat := [31, 480, 1536, 6656, 3073, 5122, 548]
theorem n1874 : Done ms1874 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1871
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1873
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1873
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1873
def ms1875 : List Nat := [31, 480, 1536, 6656, 3073, 5122]
theorem n1875 : Done ms1875 := by
  apply Done.branch 2 9 [516, 548, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1872
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1874
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1874
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1874
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1874
def ms1876 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304, 1088, 2176, 768]
theorem n1876 : Done ms1876 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1876
def ms1877 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304, 1088, 2176, 769]
theorem n1877 : Done ms1877 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1877
def ms1878 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304, 1088, 2176, 770]
theorem n1878 : Done ms1878 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1878
def ms1879 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304, 1088, 2176]
theorem n1879 : Done ms1879 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1876
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1877
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1878
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1878
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1878
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1878
def ms1880 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304, 1088, 2178]
theorem n1880 : Done ms1880 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1880
def ms1881 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304, 1088]
theorem n1881 : Done ms1881 := by
  apply Done.branch 7 11 [2176, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1879
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1880
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1880
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1880
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1880
def ms1882 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304, 1090, 1280]
theorem n1882 : Done ms1882 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1882
def ms1883 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304, 1090, 1284]
theorem n1883 : Done ms1883 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1883
def ms1884 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304, 1090]
theorem n1884 : Done ms1884 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1882
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1883
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1883
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1883
def ms1885 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2304]
theorem n1885 : Done ms1885 := by
  apply Done.branch 6 10 [1088, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1881
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1884
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1884
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1884
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1884
def ms1886 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2306, 1280]
theorem n1886 : Done ms1886 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1886
def ms1887 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2306, 1284]
theorem n1887 : Done ms1887 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1887
def ms1888 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152, 2306]
theorem n1888 : Done ms1888 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1886
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1887
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1887
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1887
def ms1889 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1152]
theorem n1889 : Done ms1889 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1885
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1888
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1888
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1888
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1888
def ms1890 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1154, 1280]
theorem n1890 : Done ms1890 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9768543210 (by decide +kernel) n1884
  · exact Done.rename 0xcba9786543120 (by decide +kernel) n1887
  · exact Done.rename 0xcba9786541320 (by decide +kernel) n1887
  · exact Done.rename 0xcba9786514320 (by decide +kernel) n1887
def ms1891 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1154, 1284]
theorem n1891 : Done ms1891 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1891
def ms1892 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112, 1154]
theorem n1892 : Done ms1892 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1890
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1891
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1891
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1891
def ms1893 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2112]
theorem n1893 : Done ms1893 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1889
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1892
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1892
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1892
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1892
def ms1894 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2114, 2176, 1088, 2304, 4098]
theorem n1894 : Done ms1894 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1894
def ms1895 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2114, 2176, 1088, 2304, 4226]
theorem n1895 : Done ms1895 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1895
def ms1896 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2114, 2176, 1088, 2304]
theorem n1896 : Done ms1896 := by
  apply Done.branch 1 12 [4098, 4226, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1894
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1895
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1895
def ms1897 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2114, 2176, 1088, 2308]
theorem n1897 : Done ms1897 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1897
def ms1898 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2114, 2176, 1088]
theorem n1898 : Done ms1898 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1896
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1897
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1897
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1897
def ms1899 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2114, 2176, 1092]
theorem n1899 : Done ms1899 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1899
def ms1900 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2114, 2176]
theorem n1900 : Done ms1900 := by
  apply Done.branch 6 10 [1088, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1898
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1899
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1899
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1899
def ms1901 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2114, 2180]
theorem n1901 : Done ms1901 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1901
def ms1902 : List Nat := [31, 480, 1536, 6656, 3073, 5152, 2114]
theorem n1902 : Done ms1902 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1900
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1901
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1901
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1901
def ms1903 : List Nat := [31, 480, 1536, 6656, 3073, 5152]
theorem n1903 : Done ms1903 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1893
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1902
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1902
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1902
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1902
def ms1904 : List Nat := [31, 480, 1536, 6656, 3073]
theorem n1904 : Done ms1904 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1805
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1875
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1875
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1875
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1875
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1903
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1903
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1903
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1903
def ms1905 : List Nat := [31, 480, 1536, 6656, 3104, 5184, 640, 768, 2176, 4352]
theorem n1905 : Done ms1905 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1905
def ms1906 : List Nat := [31, 480, 1536, 6656, 3104, 5184, 640, 768, 2176, 4353]
theorem n1906 : Done ms1906 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1906
def ms1907 : List Nat := [31, 480, 1536, 6656, 3104, 5184, 640, 768, 2176]
theorem n1907 : Done ms1907 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1905
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1906
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1906
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1906
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1906
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1906
def ms1908 : List Nat := [31, 480, 1536, 6656, 3104, 5184, 640, 768, 2177]
theorem n1908 : Done ms1908 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1908
def ms1909 : List Nat := [31, 480, 1536, 6656, 3104, 5184, 640, 768]
theorem n1909 : Done ms1909 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1907
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1908
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1908
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1908
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1908
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1908
def ms1910 : List Nat := [31, 480, 1536, 6656, 3104, 5184, 640, 769]
theorem n1910 : Done ms1910 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1910
def ms1911 : List Nat := [31, 480, 1536, 6656, 3104, 5184, 640]
theorem n1911 : Done ms1911 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1909
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1910
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1910
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1910
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1910
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1910
def ms1912 : List Nat := [31, 480, 1536, 6656, 3104, 5184, 641, 770]
theorem n1912 : Done ms1912 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1912
def ms1913 : List Nat := [31, 480, 1536, 6656, 3104, 5184, 641]
theorem n1913 : Done ms1913 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n1910
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1912
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n1912
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n1912
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n1912
def ms1914 : List Nat := [31, 480, 1536, 6656, 3104, 5184]
theorem n1914 : Done ms1914 := by
  apply Done.branch 7 9 [640, 641, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1911
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1913
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1913
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1913
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1913
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1913
def ms1915 : List Nat := [31, 480, 1536, 6656, 3104]
theorem n1915 : Done ms1915 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1854
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n1903
  · exact Done.rename 0xbca9876543201 (by decide +kernel) n1903
  · exact Done.rename 0xbca9876543021 (by decide +kernel) n1903
  · exact Done.rename 0xbca9876540321 (by decide +kernel) n1903
  · exact Done.rename 0xbca9876504321 (by decide +kernel) n1903
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1914
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n1914
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n1914
def ms1916 : List Nat := [31, 480, 1536, 6656]
theorem n1916 : Done ms1916 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1855
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1904
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1904
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1904
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1904
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1904
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1915
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1915
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1915
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1915
def ms1917 : List Nat := [31, 480, 1536]
theorem n1917 : Done ms1917 := by
  apply Done.branch 11 12 [6144, 6145, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1053
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1262
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1262
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1262
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1262
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1262
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1361
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n1361
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n1361
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n1361
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1916
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1916
def ms1918 : List Nat := [31, 480, 1537, 6145, 2560]
theorem n1918 : Done ms1918 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1008
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1226
  · exact Done.rename 0xcab9876543021 (by decide +kernel) n1226
  · exact Done.rename 0xcab9876540321 (by decide +kernel) n1226
  · exact Done.rename 0xcab9876504321 (by decide +kernel) n1226
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1316
  · exact Done.rename 0xcab9875643210 (by decide +kernel) n1316
  · exact Done.rename 0xcab9857643210 (by decide +kernel) n1316
  · exact Done.rename 0xcab9587643210 (by decide +kernel) n1316
def ms1919 : List Nat := [31, 480, 1537, 6145, 2562, 5122, 3072]
theorem n1919 : Done ms1919 := by
  apply Done.branch 9 12 [4608, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n979
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1215
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1215
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1215
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n1305
  · exact Done.rename 0xca9b875643210 (by decide +kernel) n1305
  · exact Done.rename 0xca9b857643210 (by decide +kernel) n1305
  · exact Done.rename 0xca9b587643210 (by decide +kernel) n1305
end EFLPairProofVijfVrij
