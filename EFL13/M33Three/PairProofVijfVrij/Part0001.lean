module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0000
public import EFL13.M33Three.WordsVijfVrij.Part0000
public import EFL13.M33Three.WordsVijfVrij.Part0001
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms64 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176]
theorem n64 : Done ms64 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n45
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n63
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n63
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n63
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n63
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n63
def ms65 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2304]
theorem n65 : Done ms65 := by
  apply Done.branch 7 12 [4224, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xa9cb568743210 (by decide +kernel) n44
  · exact Done.rename 0xc9ba587643201 (by decide +kernel) n62
  · exact Done.rename 0xc9ba587643021 (by decide +kernel) n62
  · exact Done.rename 0xc9ba587640321 (by decide +kernel) n62
  · exact Done.rename 0xc9ba587604321 (by decide +kernel) n62
def ms66 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4128, 576, 2080]
theorem n66 : Done ms66 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok66
def ms67 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4128, 576, 2084]
theorem n67 : Done ms67 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok67
def ms68 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4128, 576]
theorem n68 : Done ms68 := by
  apply Done.branch 5 11 [2080, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n66
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n67
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n67
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n67
def ms69 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4128, 577]
theorem n69 : Done ms69 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok69
def ms70 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4128, 580]
theorem n70 : Done ms70 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok70
def ms71 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4128]
theorem n71 : Done ms71 := by
  apply Done.branch 6 9 [576, 577, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n68
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n69
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n69
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n70
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n70
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n70
def ms72 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4129, 4352]
theorem n72 : Done ms72 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok72
def ms73 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4129, 4356]
theorem n73 : Done ms73 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok73
def ms74 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4129]
theorem n74 : Done ms74 := by
  apply Done.branch 8 12 [4352, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n72
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n73
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n73
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n73
def ms75 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4132, 1028]
theorem n75 : Done ms75 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok75
def ms76 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4132, 1156]
theorem n76 : Done ms76 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok76
def ms77 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306, 4132]
theorem n77 : Done ms77 := by
  apply Done.branch 2 10 [1028, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n75
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n76
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n76
def ms78 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177, 2306]
theorem n78 : Done ms78 := by
  apply Done.branch 5 12 [4128, 4129, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n71
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n74
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n74
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n77
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n77
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n77
def ms79 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2177]
theorem n79 : Done ms79 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n65
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n78
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n78
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n78
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n78
def ms80 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088]
theorem n80 : Done ms80 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n64
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n79
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n79
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n79
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n79
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n79
def ms81 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 576, 1056, 2177]
theorem n81 : Done ms81 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok81
def ms82 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 576, 1056, 2178]
theorem n82 : Done ms82 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok82
def ms83 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 576, 1056]
theorem n83 : Done ms83 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xac9b586743210 (by decide +kernel) n26
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n81
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n82
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n82
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n82
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n82
def ms84 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 576, 1058, 513, 129]
theorem n84 : Done ms84 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok84
def ms85 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 576, 1058, 513, 2177]
theorem n85 : Done ms85 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok85
def ms86 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 576, 1058, 513]
theorem n86 : Done ms86 := by
  apply Done.branch 0 7 [129, 2177, 4225] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n84
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n85
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n85
def ms87 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 576, 1058, 641]
theorem n87 : Done ms87 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok87
def ms88 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 576, 1058]
theorem n88 : Done ms88 := by
  apply Done.branch 0 9 [513, 641, 769] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n86
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n87
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n87
def ms89 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 576]
theorem n89 : Done ms89 := by
  apply Done.branch 5 10 [1056, 1058, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n83
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n88
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n88
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n88
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n88
def ms90 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 130, 258, 513]
theorem n90 : Done ms90 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok90
def ms91 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 130, 258, 641]
theorem n91 : Done ms91 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok91
def ms92 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 130, 258]
theorem n92 : Done ms92 := by
  apply Done.branch 0 9 [513, 641, 769] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n90
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n91
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n91
def ms93 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 130, 2306]
theorem n93 : Done ms93 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok93
def ms94 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 130]
theorem n94 : Done ms94 := by
  apply Done.branch 1 8 [258, 2306, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n92
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n93
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n93
def ms95 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 578, 33, 2178]
theorem n95 : Done ms95 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok95
def ms96 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 578, 33]
theorem n96 : Done ms96 := by
  apply Done.branch 1 7 [130, 2178, 4226] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n94
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n95
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n95
def ms97 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 578, 2081]
theorem n97 : Done ms97 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok97
def ms98 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160, 578]
theorem n98 : Done ms98 := by
  apply Done.branch 0 5 [33, 2081, 4129] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n96
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n97
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n97
def ms99 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4160]
theorem n99 : Done ms99 := by
  apply Done.branch 6 9 [576, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n89
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n98
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n98
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n98
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n98
def ms100 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 516, 2056]
theorem n100 : Done ms100 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok100
def ms101 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 516, 2088]
theorem n101 : Done ms101 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok101
def ms102 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 516, 2184]
theorem n102 : Done ms102 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok102
def ms103 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 516]
theorem n103 : Done ms103 := by
  apply Done.branch 3 11 [2056, 2088, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n100
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n101
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n102
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n102
def ms104 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 576, 644]
theorem n104 : Done ms104 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok104
def ms105 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 576]
theorem n105 : Done ms105 := by
  apply Done.branch 2 9 [516, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n103
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n104
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n104
def ms106 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 580, 2056]
theorem n106 : Done ms106 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok106
def ms107 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 580, 2088]
theorem n107 : Done ms107 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok107
def ms108 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 580, 2184]
theorem n108 : Done ms108 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok108
def ms109 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513, 580]
theorem n109 : Done ms109 := by
  apply Done.branch 3 11 [2056, 2088, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n106
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n107
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n108
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n108
def ms110 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 513]
theorem n110 : Done ms110 := by
  apply Done.branch 6 9 [576, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n105
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n109
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n109
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n109
def ms111 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162, 641]
theorem n111 : Done ms111 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok111
def ms112 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280, 4162]
theorem n112 : Done ms112 := by
  apply Done.branch 0 9 [513, 641, 769] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n110
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n111
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n111
def ms113 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1280]
theorem n113 : Done ms113 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n99
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n112
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n112
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n112
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n112
def ms114 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1282, 4353]
theorem n114 : Done ms114 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok114
def ms115 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1282, 4356, 68]
theorem n115 : Done ms115 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok115
def ms116 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1282, 4356, 580]
theorem n116 : Done ms116 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok116
def ms117 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1282, 4356]
theorem n117 : Done ms117 := by
  apply Done.branch 2 6 [68, 580] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n115
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n116
def ms118 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112, 1282]
theorem n118 : Done ms118 := by
  apply Done.branch 8 12 [4352, 4353, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xba9c756843210 (by decide +kernel) n43
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n114
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n117
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n117
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n117
def ms119 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2112]
theorem n119 : Done ms119 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n113
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n118
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n118
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n118
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n118
def ms120 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2304, 4128, 4100]
theorem n120 : Done ms120 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok120
def ms121 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2304, 4128, 4228]
theorem n121 : Done ms121 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok121
def ms122 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2304, 4128]
theorem n122 : Done ms122 := by
  apply Done.branch 2 12 [4100, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n120
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n121
  · exact Done.rename 0xcab9786543201 (by decide +kernel) n121
def ms123 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2304, 4129]
theorem n123 : Done ms123 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok123
def ms124 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2304, 4132]
theorem n124 : Done ms124 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok124
def ms125 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2304]
theorem n125 : Done ms125 := by
  apply Done.branch 5 12 [4128, 4129, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n122
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n123
  · exact Done.rename 0xcab9786543201 (by decide +kernel) n123
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n124
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n124
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n124
def ms126 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2305, 2080]
theorem n126 : Done ms126 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok126
def ms127 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2305, 2084]
theorem n127 : Done ms127 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok127
end EFLPairProofVijfVrij
