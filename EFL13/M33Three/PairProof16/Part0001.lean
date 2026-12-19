module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0000
public import EFL13.M33Three.Words16.Part0000
public import EFL13.M33Three.Words16.Part0001
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms64 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 160, 10, 17, 608]
theorem n64 : Done ms64 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok64
def ms65 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 160, 10, 17]
theorem n65 : Done ms65 := by
  apply Done.branch 5 6 [96, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n63
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n64
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n64
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n64
def ms66 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 160, 10, 529]
theorem n66 : Done ms66 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok66
def ms67 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 160, 10]
theorem n67 : Done ms67 := by
  apply Done.branch 0 4 [17, 529, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n65
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n66
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n66
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n66
def ms68 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 160, 522]
theorem n68 : Done ms68 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok68
def ms69 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 160]
theorem n69 : Done ms69 := by
  apply Done.branch 1 3 [10, 522, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n67
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n68
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n68
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n68
def ms70 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 672]
theorem n70 : Done ms70 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok70
def ms71 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80]
theorem n71 : Done ms71 := by
  apply Done.branch 5 7 [160, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n69
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n70
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n70
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n70
def ms72 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 592, 96, 144, 17]
theorem n72 : Done ms72 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok72
def ms73 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 592, 96, 144, 1041]
theorem n73 : Done ms73 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok73
def ms74 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 592, 96, 144]
theorem n74 : Done ms74 := by
  apply Done.branch 0 4 [17, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n72
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n73
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n73
def ms75 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 592, 96, 1168]
theorem n75 : Done ms75 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok75
def ms76 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 592, 96]
theorem n76 : Done ms76 := by
  apply Done.branch 4 7 [144, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n74
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n75
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n75
def ms77 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 592, 1120]
theorem n77 : Done ms77 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok77
def ms78 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 592]
theorem n78 : Done ms78 := by
  apply Done.branch 5 6 [96, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n76
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n77
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n77
def ms79 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9]
theorem n79 : Done ms79 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n71
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n78
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n78
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n78
def ms80 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 521, 17, 72, 33, 136]
theorem n80 : Done ms80 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok80
def ms81 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 521, 17, 72, 33, 1160]
theorem n81 : Done ms81 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok81
def ms82 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 521, 17, 72, 33]
theorem n82 : Done ms82 := by
  apply Done.branch 3 7 [136, 1160, 2184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n80
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n81
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n81
def ms83 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 521, 17, 72, 1057]
theorem n83 : Done ms83 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok83
def ms84 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 521, 17, 72]
theorem n84 : Done ms84 := by
  apply Done.branch 0 5 [33, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n82
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n83
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n83
def ms85 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 521, 17, 1096]
theorem n85 : Done ms85 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok85
def ms86 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 521, 17]
theorem n86 : Done ms86 := by
  apply Done.branch 3 6 [72, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n84
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n85
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n85
def ms87 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 521, 1041]
theorem n87 : Done ms87 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok87
def ms88 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 521]
theorem n88 : Done ms88 := by
  apply Done.branch 0 4 [17, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n86
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n87
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n87
def ms89 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262]
theorem n89 : Done ms89 := by
  apply Done.branch 0 3 [9, 521, 1033, 2057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n79
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n88
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n88
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n88
def ms90 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1025, 2112, 1152, 2049, 576]
theorem n90 : Done ms90 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok90
def ms91 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1025, 2112, 1152, 2049, 580]
theorem n91 : Done ms91 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok91
def ms92 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1025, 2112, 1152, 2049]
theorem n92 : Done ms92 := by
  apply Done.branch 6 9 [576, 580, 584, 592, 608] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n90
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n91
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n91
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n91
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n91
def ms93 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1025, 2112, 1152, 2053]
theorem n93 : Done ms93 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok93
def ms94 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1025, 2112, 1152]
theorem n94 : Done ms94 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n92
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n93
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n93
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n93
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n93
def ms95 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1025, 2112, 1156]
theorem n95 : Done ms95 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok95
def ms96 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1025, 2112]
theorem n96 : Done ms96 := by
  apply Done.branch 7 10 [1152, 1156, 1160, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n94
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n95
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n95
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n95
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n95
def ms97 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1025, 2116]
theorem n97 : Done ms97 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok97
def ms98 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1025]
theorem n98 : Done ms98 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n96
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n97
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n97
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n97
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n97
def ms99 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1029, 1088]
theorem n99 : Done ms99 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok99
def ms100 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1029, 1096]
theorem n100 : Done ms100 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok100
def ms101 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770, 1029]
theorem n101 : Done ms101 := by
  apply Done.branch 6 10 [1088, 1096, 1104, 1120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n99
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n100
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n100
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n100
def ms102 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 770]
theorem n102 : Done ms102 := by
  apply Done.branch 0 10 [1025, 1029, 1033, 1041, 1057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n98
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n101
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n101
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n101
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n101
def ms103 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129]
theorem n103 : Done ms103 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n60
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n89
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n89
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n89
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n89
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n102
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n102
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n102
def ms104 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 72, 17, 34, 80]
theorem n104 : Done ms104 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok104
def ms105 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 72, 17, 34, 592]
theorem n105 : Done ms105 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok105
def ms106 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 72, 17, 34]
theorem n106 : Done ms106 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n104
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n105
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n105
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n105
def ms107 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 72, 17, 546]
theorem n107 : Done ms107 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok107
def ms108 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 72, 17]
theorem n108 : Done ms108 := by
  apply Done.branch 1 5 [34, 546, 1058, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n106
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n107
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n107
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n107
def ms109 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 72, 529]
theorem n109 : Done ms109 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok109
def ms110 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 72]
theorem n110 : Done ms110 := by
  apply Done.branch 0 4 [17, 529, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n108
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n109
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n109
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n109
def ms111 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 584, 80]
theorem n111 : Done ms111 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok111
def ms112 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 584, 1104]
theorem n112 : Done ms112 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok112
def ms113 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262, 584]
theorem n113 : Done ms113 := by
  apply Done.branch 4 6 [80, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n111
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n112
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n112
def ms114 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 262]
theorem n114 : Done ms114 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n110
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n113
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n113
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n113
def ms115 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 266, 80, 33, 18, 96]
theorem n115 : Done ms115 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok115
def ms116 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 266, 80, 33, 18, 608]
theorem n116 : Done ms116 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok116
def ms117 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 266, 80, 33, 18]
theorem n117 : Done ms117 := by
  apply Done.branch 5 6 [96, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n115
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n116
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n116
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n116
def ms118 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 266, 80, 33, 530]
theorem n118 : Done ms118 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok118
def ms119 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 266, 80, 33]
theorem n119 : Done ms119 := by
  apply Done.branch 1 4 [18, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n117
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n118
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n118
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n118
def ms120 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 266, 80, 545]
theorem n120 : Done ms120 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok120
def ms121 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 266, 80]
theorem n121 : Done ms121 := by
  apply Done.branch 0 5 [33, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n119
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n120
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n120
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n120
def ms122 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 266, 592]
theorem n122 : Done ms122 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok122
def ms123 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 266]
theorem n123 : Done ms123 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n121
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n122
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n122
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n122
def ms124 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 770, 1025, 2176, 1152]
theorem n124 : Done ms124 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok124
def ms125 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 770, 1025, 2176, 1160]
theorem n125 : Done ms125 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok125
def ms126 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 770, 1025, 2176]
theorem n126 : Done ms126 := by
  apply Done.branch 7 10 [1152, 1160, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n124
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n125
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n125
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n125
def ms127 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 770, 1025, 2184]
theorem n127 : Done ms127 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok127
end EFLPairProof16
