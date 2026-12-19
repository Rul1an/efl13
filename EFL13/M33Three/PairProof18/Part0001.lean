module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0000
public import EFL13.M33Three.Words18.Part0000
public import EFL13.M33Three.Words18.Part0001
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms64 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 130, 260, 144]
theorem n64 : Done ms64 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n62
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n63
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n63
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n63
def ms65 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 130, 260, 656]
theorem n65 : Done ms65 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok65
def ms66 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 130, 260]
theorem n66 : Done ms66 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n64
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n65
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n65
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n65
def ms67 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 130, 772]
theorem n67 : Done ms67 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok67
def ms68 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 130]
theorem n68 : Done ms68 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n66
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n67
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n67
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n67
def ms69 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 642, 132]
theorem n69 : Done ms69 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok69
def ms70 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 642, 1156]
theorem n70 : Done ms70 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok70
def ms71 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 642]
theorem n71 : Done ms71 := by
  apply Done.branch 2 7 [132, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n69
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n70
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n70
def ms72 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33]
theorem n72 : Done ms72 := by
  apply Done.branch 1 7 [130, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n68
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n71
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n71
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n71
def ms73 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 161, 258]
theorem n73 : Done ms73 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok73
def ms74 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 161, 770]
theorem n74 : Done ms74 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok74
def ms75 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 161]
theorem n75 : Done ms75 := by
  apply Done.branch 1 8 [258, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n73
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n74
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n74
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n74
def ms76 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 160, 257, 288, 129, 520]
theorem n76 : Done ms76 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok76
def ms77 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 160, 257, 288, 129, 648]
theorem n77 : Done ms77 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok77
def ms78 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 160, 257, 288, 129]
theorem n78 : Done ms78 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n76
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n77
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n77
def ms79 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 160, 257, 288, 1153]
theorem n79 : Done ms79 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok79
def ms80 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 160, 257, 288]
theorem n80 : Done ms80 := by
  apply Done.branch 0 7 [129, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n78
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n79
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n79
def ms81 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 160, 257, 1312]
theorem n81 : Done ms81 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok81
def ms82 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 160, 257]
theorem n82 : Done ms82 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n80
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n81
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n81
def ms83 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 160, 1281]
theorem n83 : Done ms83 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok83
def ms84 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 160]
theorem n84 : Done ms84 := by
  apply Done.branch 0 8 [257, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n82
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n83
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n83
def ms85 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545, 1184]
theorem n85 : Done ms85 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok85
def ms86 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 545]
theorem n86 : Done ms86 := by
  apply Done.branch 5 7 [160, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n84
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n85
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n85
def ms87 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18]
theorem n87 : Done ms87 := by
  apply Done.branch 0 5 [33, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n72
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n75
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n75
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n86
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n86
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n86
def ms88 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 82, 33, 132]
theorem n88 : Done ms88 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok88
def ms89 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 82, 33, 644]
theorem n89 : Done ms89 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok89
def ms90 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 82, 33]
theorem n90 : Done ms90 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n88
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n89
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n89
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n89
def ms91 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 82, 161]
theorem n91 : Done ms91 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok91
def ms92 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 82, 545]
theorem n92 : Done ms92 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok92
def ms93 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 82]
theorem n93 : Done ms93 := by
  apply Done.branch 0 5 [33, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n90
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n91
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n91
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n92
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n92
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n92
def ms94 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 146, 260, 96, 257]
theorem n94 : Done ms94 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok94
def ms95 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 146, 260, 96, 289]
theorem n95 : Done ms95 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok95
def ms96 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 146, 260, 96, 769]
theorem n96 : Done ms96 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok96
def ms97 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 146, 260, 96]
theorem n97 : Done ms97 := by
  apply Done.branch 0 8 [257, 289, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n94
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n95
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n96
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n96
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n96
def ms98 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 146, 260, 608]
theorem n98 : Done ms98 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok98
def ms99 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 146, 260]
theorem n99 : Done ms99 := by
  apply Done.branch 5 6 [96, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n97
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n98
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n98
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n98
def ms100 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 146, 772]
theorem n100 : Done ms100 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok100
def ms101 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 146]
theorem n101 : Done ms101 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n99
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n100
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n100
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n100
def ms102 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 530, 130, 272, 160]
theorem n102 : Done ms102 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok102
def ms103 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 530, 130, 272, 161]
theorem n103 : Done ms103 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok103
def ms104 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 530, 130, 272, 672]
theorem n104 : Done ms104 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok104
def ms105 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 530, 130, 272, 1184]
theorem n105 : Done ms105 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok105
def ms106 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 530, 130, 272]
theorem n106 : Done ms106 := by
  apply Done.branch 5 7 [160, 161, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n102
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n103
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n104
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n105
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n105
def ms107 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 530, 130, 1296]
theorem n107 : Done ms107 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok107
def ms108 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 530, 130]
theorem n108 : Done ms108 := by
  apply Done.branch 4 8 [272, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n106
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n107
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n107
def ms109 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 530, 1154]
theorem n109 : Done ms109 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok109
def ms110 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 530]
theorem n110 : Done ms110 := by
  apply Done.branch 1 7 [130, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n108
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n109
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n109
def ms111 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73]
theorem n111 : Done ms111 := by
  apply Done.branch 1 4 [18, 82, 146, 274, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n87
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n93
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n101
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n101
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n110
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n110
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n110
def ms112 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6]
theorem n112 : Done ms112 := by
  apply Done.branch 0 3 [9, 73, 137, 265, 521, 1033, 2057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n61
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n111
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n111
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n111
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n111
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n111
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n111
def ms113 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 18, 33, 144, 288]
theorem n113 : Done ms113 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok113
def ms114 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 18, 33, 144, 800]
theorem n114 : Done ms114 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok114
def ms115 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 18, 33, 144]
theorem n115 : Done ms115 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n113
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n114
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n114
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n114
def ms116 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 18, 33, 656]
theorem n116 : Done ms116 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok116
def ms117 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 18, 33]
theorem n117 : Done ms117 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n115
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n116
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n116
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n116
def ms118 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 18, 161]
theorem n118 : Done ms118 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok118
def ms119 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 18, 545]
theorem n119 : Done ms119 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok119
def ms120 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 18]
theorem n120 : Done ms120 := by
  apply Done.branch 0 5 [33, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n117
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n118
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n118
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n119
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n119
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n119
def ms121 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 146, 288]
theorem n121 : Done ms121 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok121
def ms122 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 146, 289]
theorem n122 : Done ms122 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok122
def ms123 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 146, 800]
theorem n123 : Done ms123 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok123
def ms124 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 146]
theorem n124 : Done ms124 := by
  apply Done.branch 5 8 [288, 289, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n121
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n122
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n123
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n123
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n123
def ms125 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 530, 144, 258]
theorem n125 : Done ms125 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok125
def ms126 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 530, 144, 1282]
theorem n126 : Done ms126 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok126
def ms127 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 530, 144]
theorem n127 : Done ms127 := by
  apply Done.branch 1 8 [258, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n125
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n126
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n126
end EFLPairProof18
