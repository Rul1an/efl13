module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0016
public import EFL13.M33Three.PairProofVijfVrij.Part0019
public import EFL13.M33Three.PairProofVijfVrij.Part0021
public import EFL13.M33Three.PairProofVijfVrij.Part0029
public import EFL13.M33Three.PairProofVijfVrij.Part0030
public import EFL13.M33Three.PairProofVijfVrij.Part0031
public import EFL13.M33Three.WordsVijfVrij.Part0016
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms2048 : List Nat := [31, 480, 1537, 6656, 3104, 5184, 640, 770]
theorem n2048 : Done ms2048 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2048
def ms2049 : List Nat := [31, 480, 1537, 6656, 3104, 5184, 640]
theorem n2049 : Done ms2049 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2047
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2048
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2048
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2048
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2048
def ms2050 : List Nat := [31, 480, 1537, 6656, 3104, 5184, 642]
theorem n2050 : Done ms2050 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2050
def ms2051 : List Nat := [31, 480, 1537, 6656, 3104, 5184]
theorem n2051 : Done ms2051 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2049
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2050
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2050
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2050
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2050
def ms2052 : List Nat := [31, 480, 1537, 6656, 3104]
theorem n2052 : Done ms2052 := by
  apply Done.branch 10 12 [5120, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9cab876543210 (by decide +kernel) n1903
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n2045
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n2045
  · exact Done.rename 0xbca9876541320 (by decide +kernel) n2045
  · exact Done.rename 0xbca9876514320 (by decide +kernel) n2045
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2051
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2051
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2051
def ms2053 : List Nat := [31, 480, 1537, 6656]
theorem n2053 : Done ms2053 := by
  apply Done.branch 10 11 [3072, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ab876543210 (by decide +kernel) n1904
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2046
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2046
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2046
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2046
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2052
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n2052
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n2052
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n2052
def ms2054 : List Nat := [31, 480, 1537]
theorem n2054 : Done ms2054 := by
  apply Done.branch 11 12 [6144, 6145, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n1262
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1962
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2001
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n2001
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n2001
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n2001
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2029
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n2029
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n2029
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n2029
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2053
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n2053
def ms2055 : List Nat := [31, 480, 1568, 6176, 2560]
theorem n2055 : Done ms2055 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1046
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1255
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1255
  · exact Done.rename 0xcab9876543021 (by decide +kernel) n1255
  · exact Done.rename 0xcab9876540321 (by decide +kernel) n1255
  · exact Done.rename 0xcab9876504321 (by decide +kernel) n1255
  · exact Done.rename 0xcab9875643210 (by decide +kernel) n1345
  · exact Done.rename 0xcab9857643210 (by decide +kernel) n1345
  · exact Done.rename 0xcab9587643210 (by decide +kernel) n1345
def ms2056 : List Nat := [31, 480, 1568, 6176, 2561]
theorem n2056 : Done ms2056 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b876543210 (by decide +kernel) n1255
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1953
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1990
  · exact Done.rename 0xcab9876543120 (by decide +kernel) n1990
  · exact Done.rename 0xcab9876541320 (by decide +kernel) n1990
  · exact Done.rename 0xcab9876514320 (by decide +kernel) n1990
  · exact Done.rename 0xcab9875643210 (by decide +kernel) n2018
  · exact Done.rename 0xcab9857643210 (by decide +kernel) n2018
  · exact Done.rename 0xcab9587643210 (by decide +kernel) n2018
def ms2057 : List Nat := [31, 480, 1568, 6176, 2624, 5184, 3072, 4736]
theorem n2057 : Done ms2057 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2057
def ms2058 : List Nat := [31, 480, 1568, 6176, 2624, 5184, 3072]
theorem n2058 : Done ms2058 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1043
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n1252
  · exact Done.rename 0xca9b876543201 (by decide +kernel) n1252
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1252
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1252
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1252
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2057
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2057
def ms2059 : List Nat := [31, 480, 1568, 6176, 2624, 5184, 3073, 4736]
theorem n2059 : Done ms2059 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2059
def ms2060 : List Nat := [31, 480, 1568, 6176, 2624, 5184, 3073]
theorem n2060 : Done ms2060 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1252
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1950
  · exact Done.rename 0xacb9876543201 (by decide +kernel) n1987
  · exact Done.rename 0xacb9876543021 (by decide +kernel) n1987
  · exact Done.rename 0xacb9876540321 (by decide +kernel) n1987
  · exact Done.rename 0xacb9876504321 (by decide +kernel) n1987
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2059
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2059
def ms2061 : List Nat := [31, 480, 1568, 6176, 2624, 5184, 3200]
theorem n2061 : Done ms2061 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2061
def ms2062 : List Nat := [31, 480, 1568, 6176, 2624, 5184]
theorem n2062 : Done ms2062 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2058
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2060
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n2060
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n2060
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n2060
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n2060
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2061
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2061
def ms2063 : List Nat := [31, 480, 1568, 6176, 2624, 5248, 768, 1280]
theorem n2063 : Done ms2063 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2063
def ms2064 : List Nat := [31, 480, 1568, 6176, 2624, 5248, 768, 1281]
theorem n2064 : Done ms2064 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2064
def ms2065 : List Nat := [31, 480, 1568, 6176, 2624, 5248, 768, 3328]
theorem n2065 : Done ms2065 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2065
def ms2066 : List Nat := [31, 480, 1568, 6176, 2624, 5248, 768]
theorem n2066 : Done ms2066 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2063
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2064
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n2064
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n2064
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n2064
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n2064
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2065
def ms2067 : List Nat := [31, 480, 1568, 6176, 2624, 5248, 769]
theorem n2067 : Done ms2067 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2067
def ms2068 : List Nat := [31, 480, 1568, 6176, 2624, 5248, 4864]
theorem n2068 : Done ms2068 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2068
def ms2069 : List Nat := [31, 480, 1568, 6176, 2624, 5248]
theorem n2069 : Done ms2069 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2066
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2067
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n2067
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n2067
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n2067
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n2067
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2068
def ms2070 : List Nat := [31, 480, 1568, 6176, 2624]
theorem n2070 : Done ms2070 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5184, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b875643210 (by decide +kernel) n1345
  · exact Done.rename 0xac9b875643210 (by decide +kernel) n2018
  · exact Done.rename 0xac9b875643201 (by decide +kernel) n2018
  · exact Done.rename 0xac9b875643021 (by decide +kernel) n2018
  · exact Done.rename 0xac9b875640321 (by decide +kernel) n2018
  · exact Done.rename 0xac9b875604321 (by decide +kernel) n2018
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2062
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2069
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2069
def ms2071 : List Nat := [31, 480, 1568, 6176]
theorem n2071 : Done ms2071 := by
  apply Done.branch 9 11 [2560, 2561, 2562, 2564, 2568, 2576, 2624, 2688, 2816] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2055
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2056
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n2056
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n2056
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n2056
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n2056
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2070
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2070
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2070
def ms2072 : List Nat := [31, 480, 1568, 6208, 2560]
theorem n2072 : Done ms2072 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1051
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1260
  · exact Done.rename 0xcab9876543201 (by decide +kernel) n1260
  · exact Done.rename 0xcab9876543021 (by decide +kernel) n1260
  · exact Done.rename 0xcab9876540321 (by decide +kernel) n1260
  · exact Done.rename 0xcab9876504321 (by decide +kernel) n1260
  · exact Done.rename 0xcab9857643210 (by decide +kernel) n1359
  · exact Done.rename 0xcab9587643210 (by decide +kernel) n1359
def ms2073 : List Nat := [31, 480, 1568, 6208, 2561]
theorem n2073 : Done ms2073 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b876543210 (by decide +kernel) n1260
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1960
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n1999
  · exact Done.rename 0xcab9876543120 (by decide +kernel) n1999
  · exact Done.rename 0xcab9876541320 (by decide +kernel) n1999
  · exact Done.rename 0xcab9876514320 (by decide +kernel) n1999
  · exact Done.rename 0xcab9857643210 (by decide +kernel) n2027
  · exact Done.rename 0xcab9587643210 (by decide +kernel) n2027
def ms2074 : List Nat := [31, 480, 1568, 6208, 2688, 5376, 3072]
theorem n2074 : Done ms2074 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9786543210 (by decide +kernel) n1049
  · exact Done.rename 0xca9b876543210 (by decide +kernel) n1258
  · exact Done.rename 0xca9b876543201 (by decide +kernel) n1258
  · exact Done.rename 0xca9b876543021 (by decide +kernel) n1258
  · exact Done.rename 0xca9b876540321 (by decide +kernel) n1258
  · exact Done.rename 0xca9b876504321 (by decide +kernel) n1258
def ms2075 : List Nat := [31, 480, 1568, 6208, 2688, 5376, 3073]
theorem n2075 : Done ms2075 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2075
def ms2076 : List Nat := [31, 480, 1568, 6208, 2688, 5376]
theorem n2076 : Done ms2076 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2074
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2075
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n2075
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n2075
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n2075
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n2075
def ms2077 : List Nat := [31, 480, 1568, 6208, 2688]
theorem n2077 : Done ms2077 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b857643210 (by decide +kernel) n1359
  · exact Done.rename 0xac9b857643210 (by decide +kernel) n2027
  · exact Done.rename 0xac9b857643201 (by decide +kernel) n2027
  · exact Done.rename 0xac9b857643021 (by decide +kernel) n2027
  · exact Done.rename 0xac9b857640321 (by decide +kernel) n2027
  · exact Done.rename 0xac9b857604321 (by decide +kernel) n2027
  · exact Done.rename 0xcab9857643210 (by decide +kernel) n2069
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2076
def ms2078 : List Nat := [31, 480, 1568, 6208]
theorem n2078 : Done ms2078 := by
  apply Done.branch 9 11 [2560, 2561, 2562, 2564, 2568, 2576, 2688, 2816] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2072
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2073
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n2073
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n2073
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n2073
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n2073
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2077
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2077
def ms2079 : List Nat := [31, 480, 1568, 6656, 3136, 5248, 768]
theorem n2079 : Done ms2079 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2079
def ms2080 : List Nat := [31, 480, 1568, 6656, 3136, 5248, 769]
theorem n2080 : Done ms2080 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok2080
def ms2081 : List Nat := [31, 480, 1568, 6656, 3136, 5248]
theorem n2081 : Done ms2081 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2079
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2080
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n2080
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n2080
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n2080
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n2080
def ms2082 : List Nat := [31, 480, 1568, 6656, 3136]
theorem n2082 : Done ms2082 := by
  apply Done.branch 10 12 [5120, 5121, 5122, 5124, 5128, 5136, 5248, 5376] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9cab876543210 (by decide +kernel) n1914
  · exact Done.rename 0x9cab876543210 (by decide +kernel) n2051
  · exact Done.rename 0x9cab876543201 (by decide +kernel) n2051
  · exact Done.rename 0x9cab876543021 (by decide +kernel) n2051
  · exact Done.rename 0x9cab876540321 (by decide +kernel) n2051
  · exact Done.rename 0x9cab876504321 (by decide +kernel) n2051
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2081
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n2081
def ms2083 : List Nat := [31, 480, 1568, 6656]
theorem n2083 : Done ms2083 := by
  apply Done.branch 10 11 [3072, 3073, 3074, 3076, 3080, 3088, 3136, 3200, 3328] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ab876543210 (by decide +kernel) n1915
  · exact Done.rename 0xc9ab876543210 (by decide +kernel) n2052
  · exact Done.rename 0xc9ab876543201 (by decide +kernel) n2052
  · exact Done.rename 0xc9ab876543021 (by decide +kernel) n2052
  · exact Done.rename 0xc9ab876540321 (by decide +kernel) n2052
  · exact Done.rename 0xc9ab876504321 (by decide +kernel) n2052
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2082
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2082
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2082
def ms2084 : List Nat := [31, 480, 1568]
theorem n2084 : Done ms2084 := by
  apply Done.branch 11 12 [6144, 6145, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n1361
  · exact Done.rename 0xa9cb876543210 (by decide +kernel) n2029
  · exact Done.rename 0xa9cb876543201 (by decide +kernel) n2029
  · exact Done.rename 0xa9cb876543021 (by decide +kernel) n2029
  · exact Done.rename 0xa9cb876540321 (by decide +kernel) n2029
  · exact Done.rename 0xa9cb876504321 (by decide +kernel) n2029
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2071
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2078
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n2078
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n2078
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2083
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n2083
def ms2085 : List Nat := [31, 480, 3584]
theorem n2085 : Done ms2085 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n1916
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n2053
  · exact Done.rename 0xacb9876543201 (by decide +kernel) n2053
  · exact Done.rename 0xacb9876543021 (by decide +kernel) n2053
  · exact Done.rename 0xacb9876540321 (by decide +kernel) n2053
  · exact Done.rename 0xacb9876504321 (by decide +kernel) n2053
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n2083
  · exact Done.rename 0xacb9875643210 (by decide +kernel) n2083
  · exact Done.rename 0xacb9857643210 (by decide +kernel) n2083
  · exact Done.rename 0xacb9587643210 (by decide +kernel) n2083
def ms2086 : List Nat := [31, 480]
theorem n2086 : Done ms2086 := by
  apply Done.branch 9 10 [1536, 1537, 1538, 1540, 1544, 1552, 1568, 1600, 1664, 1792, 3584, 5632] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1917
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2054
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n2054
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n2054
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n2054
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n2054
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2084
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n2084
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n2084
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n2084
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2085
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n2085
end EFLPairProofVijfVrij
