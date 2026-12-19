module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof19.Part0000
public import EFL13.M33Three.Words19.Part0000
public import EFL13.M33Three.Words19.Part0001
@[expose] public section
namespace EFLPairProof19
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms64 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 1156, 260, 144]
theorem n64 : Done ms64 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok64
def ms65 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 1156, 260, 656]
theorem n65 : Done ms65 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok65
def ms66 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 1156, 260, 2192]
theorem n66 : Done ms66 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok66
def ms67 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 1156, 260]
theorem n67 : Done ms67 := by
  apply Done.branch 4 7 [144, 656, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n64
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n65
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n66
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n66
def ms68 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 1156, 2308]
theorem n68 : Done ms68 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok68
def ms69 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 1156]
theorem n69 : Done ms69 := by
  apply Done.branch 2 8 [260, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n67
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n68
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n68
def ms70 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72]
theorem n70 : Done ms70 := by
  apply Done.branch 2 7 [132, 1156, 2180, 4228] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n63
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n69
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n69
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n69
def ms71 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 1096, 656]
theorem n71 : Done ms71 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok71
def ms72 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 1096, 2192]
theorem n72 : Done ms72 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok72
def ms73 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 1096]
theorem n73 : Done ms73 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867524310 (by decide +kernel) n44
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n71
  · exact Done.rename 0xcb9a876542310 (by decide +kernel) n71
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n72
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n72
def ms74 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580]
theorem n74 : Done ms74 := by
  apply Done.branch 3 6 [72, 1096, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n70
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n73
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n73
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n73
def ms75 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33]
theorem n75 : Done ms75 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116, 4164] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n46
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n74
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n74
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n74
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n74
def ms76 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 520, 2049, 4100, 528, 1025]
theorem n76 : Done ms76 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok76
def ms77 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 520, 2049, 4100, 528, 1089]
theorem n77 : Done ms77 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok77
def ms78 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 520, 2049, 4100, 528]
theorem n78 : Done ms78 := by
  apply Done.branch 0 10 [1025, 1089, 1153, 1281] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n76
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n77
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n77
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n77
def ms79 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 520, 2049, 4100, 592]
theorem n79 : Done ms79 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok79
def ms80 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 520, 2049, 4100]
theorem n80 : Done ms80 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n78
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n79
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n79
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n79
def ms81 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 520, 2049, 4164]
theorem n81 : Done ms81 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok81
def ms82 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 520, 2049]
theorem n82 : Done ms82 := by
  apply Done.branch 2 12 [4100, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n80
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n81
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n81
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n81
def ms83 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 520, 2113]
theorem n83 : Done ms83 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok83
def ms84 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 520]
theorem n84 : Done ms84 := by
  apply Done.branch 0 11 [2049, 2113, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n82
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n83
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n83
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n83
def ms85 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 584, 68, 2052]
theorem n85 : Done ms85 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok85
def ms86 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 584, 68, 2180]
theorem n86 : Done ms86 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok86
def ms87 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 584, 68]
theorem n87 : Done ms87 := by
  apply Done.branch 2 11 [2052, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n85
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n86
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n86
def ms88 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 584, 2116]
theorem n88 : Done ms88 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok88
def ms89 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028, 584]
theorem n89 : Done ms89 := by
  apply Done.branch 2 6 [68, 2116, 4164] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n87
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n88
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n88
def ms90 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1028]
theorem n90 : Done ms90 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n84
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n89
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n89
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n89
def ms91 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1092, 2052, 2080, 576]
theorem n91 : Done ms91 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok91
def ms92 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1092, 2052, 2080, 584]
theorem n92 : Done ms92 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok92
def ms93 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1092, 2052, 2080]
theorem n93 : Done ms93 := by
  apply Done.branch 6 9 [576, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n91
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n92
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n92
def ms94 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1092, 2052, 2088]
theorem n94 : Done ms94 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok94
def ms95 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1092, 2052]
theorem n95 : Done ms95 := by
  apply Done.branch 5 11 [2080, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n93
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n94
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n94
def ms96 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1092, 2180]
theorem n96 : Done ms96 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok96
def ms97 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36, 1092]
theorem n97 : Done ms97 := by
  apply Done.branch 2 11 [2052, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n95
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n96
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n96
def ms98 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 36]
theorem n98 : Done ms98 := by
  apply Done.branch 2 10 [1028, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n90
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n97
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n97
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n97
def ms99 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 1060, 520, 1040, 2049, 4100]
theorem n99 : Done ms99 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok99
def ms100 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 1060, 520, 1040, 2049, 4164]
theorem n100 : Done ms100 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok100
def ms101 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 1060, 520, 1040, 2049]
theorem n101 : Done ms101 := by
  apply Done.branch 2 12 [4100, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n99
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n100
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n100
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n100
def ms102 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 1060, 520, 1040, 2113]
theorem n102 : Done ms102 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok102
def ms103 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 1060, 520, 1040]
theorem n103 : Done ms103 := by
  apply Done.branch 0 11 [2049, 2113, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n101
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n102
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n102
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n102
def ms104 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 1060, 520, 1104]
theorem n104 : Done ms104 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok104
def ms105 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 1060, 520]
theorem n105 : Done ms105 := by
  apply Done.branch 4 10 [1040, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n103
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n104
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n104
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n104
def ms106 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 1060, 584]
theorem n106 : Done ms106 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok106
def ms107 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545, 1060]
theorem n107 : Done ms107 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n105
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n106
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n106
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n106
def ms108 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 545]
theorem n108 : Done ms108 := by
  apply Done.branch 2 5 [36, 1060, 2084, 4132] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n98
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n107
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n107
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n107
def ms109 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17]
theorem n109 : Done ms109 := by
  apply Done.branch 0 5 [33, 545, 1057, 2081, 4129] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n75
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n108
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n108
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n108
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n108
def ms110 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 257, 72, 132, 272]
theorem n110 : Done ms110 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok110
def ms111 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 257, 72, 132, 784]
theorem n111 : Done ms111 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok111
def ms112 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 257, 72, 132]
theorem n112 : Done ms112 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n110
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n111
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n111
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n111
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n111
def ms113 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 257, 72, 644]
theorem n113 : Done ms113 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok113
def ms114 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 257, 72]
theorem n114 : Done ms114 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180, 4228] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n112
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n113
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n113
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n113
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n113
def ms115 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 257, 584]
theorem n115 : Done ms115 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok115
def ms116 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 257]
theorem n116 : Done ms116 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n114
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n115
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n115
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n115
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n115
def ms117 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 769, 260]
theorem n117 : Done ms117 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok117
def ms118 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 769, 1284]
theorem n118 : Done ms118 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok118
def ms119 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136, 769]
theorem n119 : Done ms119 := by
  apply Done.branch 2 8 [260, 1284, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n117
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n118
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n118
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n118
def ms120 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 136]
theorem n120 : Done ms120 := by
  apply Done.branch 0 8 [257, 769, 1281, 2305, 4353] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n116
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n119
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n119
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n119
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n119
def ms121 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 648, 264, 129]
theorem n121 : Done ms121 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok121
def ms122 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 648, 264]
theorem n122 : Done ms122 := by
  apply Done.branch 0 7 [129, 1153, 2177, 4225] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n121
  · exact Done.rename 0xcb9a687542310 (by decide +kernel) n118
  · exact Done.rename 0xc9ba687542310 (by decide +kernel) n118
  · exact Done.rename 0x9cba687542310 (by decide +kernel) n118
def ms123 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 648, 1288]
theorem n123 : Done ms123 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok123
def ms124 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68, 648]
theorem n124 : Done ms124 := by
  apply Done.branch 3 8 [264, 1288, 2312, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n122
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n123
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n123
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n123
def ms125 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 68]
theorem n125 : Done ms125 := by
  apply Done.branch 3 7 [136, 648, 1160, 2184, 4232] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n120
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n124
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n124
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n124
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n124
def ms126 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 580, 72, 132, 260, 65]
theorem n126 : Done ms126 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok126
def ms127 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 580, 72, 132, 260, 1089]
theorem n127 : Done ms127 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok127
end EFLPairProof19
