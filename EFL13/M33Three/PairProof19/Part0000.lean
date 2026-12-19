module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.Words19.Part0000
@[expose] public section
namespace EFLPairProof19
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms0 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 65, 144, 264, 40]
theorem n0 : Done ms0 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok0
def ms1 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 65, 144, 264, 552]
theorem n1 : Done ms1 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok1
def ms2 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 65, 144, 264]
theorem n2 : Done ms2 := by
  apply Done.branch 3 5 [40, 552, 1064, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n0
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n1
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n1
def ms3 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 65, 144, 776]
theorem n3 : Done ms3 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok3
def ms4 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 65, 144]
theorem n4 : Done ms4 := by
  apply Done.branch 3 8 [264, 776, 1288, 2312, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n3
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n3
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n3
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n3
def ms5 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 65, 656]
theorem n5 : Done ms5 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok5
def ms6 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 65]
theorem n6 : Done ms6 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n4
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n5
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n5
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n5
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n5
def ms7 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 577, 72]
theorem n7 : Done ms7 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok7
def ms8 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 577, 1096]
theorem n8 : Done ms8 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok8
def ms9 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36, 577]
theorem n9 : Done ms9 := by
  apply Done.branch 3 6 [72, 1096, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n7
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n8
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n8
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n8
def ms10 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 36]
theorem n10 : Done ms10 := by
  apply Done.branch 0 6 [65, 577, 1089, 2113, 4161] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n6
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n9
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n9
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n9
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n9
def ms11 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 40, 132, 48, 260]
theorem n11 : Done ms11 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok11
def ms12 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 40, 132, 48, 1284]
theorem n12 : Done ms12 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok12
def ms13 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 40, 132, 48]
theorem n13 : Done ms13 := by
  apply Done.branch 2 8 [260, 1284, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n11
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n12
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n12
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n12
def ms14 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 40, 132, 1072]
theorem n14 : Done ms14 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok14
def ms15 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 40, 132]
theorem n15 : Done ms15 := by
  apply Done.branch 4 5 [48, 1072, 2096, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n13
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n14
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n14
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n14
def ms16 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 40, 1156]
theorem n16 : Done ms16 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok16
def ms17 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 40]
theorem n17 : Done ms17 := by
  apply Done.branch 2 7 [132, 1156, 2180, 4228] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n15
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n16
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n16
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n16
def ms18 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 1064, 257]
theorem n18 : Done ms18 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok18
def ms19 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 1064, 769]
theorem n19 : Done ms19 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok19
def ms20 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 1064, 2305]
theorem n20 : Done ms20 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok20
def ms21 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548, 1064]
theorem n21 : Done ms21 := by
  apply Done.branch 0 8 [257, 769, 1281, 2305, 4353] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n18
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n19
  · exact Done.rename 0xcb9a867542310 (by decide +kernel) n19
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n20
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n20
def ms22 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272, 548]
theorem n22 : Done ms22 := by
  apply Done.branch 3 5 [40, 1064, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n17
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n21
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n21
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n21
def ms23 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 272]
theorem n23 : Done ms23 := by
  apply Done.branch 2 5 [36, 548, 1060, 2084, 4132] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n10
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n22
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n22
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n22
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n22
def ms24 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 784, 48, 257, 80]
theorem n24 : Done ms24 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok24
def ms25 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 784, 48, 257, 1104]
theorem n25 : Done ms25 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok25
def ms26 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 784, 48, 257]
theorem n26 : Done ms26 := by
  apply Done.branch 4 6 [80, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n24
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n25
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n25
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n25
def ms27 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 784, 48, 1281]
theorem n27 : Done ms27 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok27
def ms28 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 784, 48]
theorem n28 : Done ms28 := by
  apply Done.branch 0 8 [257, 1281, 2305, 4353] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n26
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n27
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n27
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n27
def ms29 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 784, 1072]
theorem n29 : Done ms29 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok29
def ms30 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136, 784]
theorem n30 : Done ms30 := by
  apply Done.branch 4 5 [48, 1072, 2096, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n28
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n29
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n29
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n29
def ms31 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 136]
theorem n31 : Done ms31 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n23
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n30
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n30
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n30
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n30
def ms32 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 144, 264, 40, 129, 72]
theorem n32 : Done ms32 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok32
def ms33 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 144, 264, 40, 129, 1096]
theorem n33 : Done ms33 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok33
def ms34 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 144, 264, 40, 129]
theorem n34 : Done ms34 := by
  apply Done.branch 3 6 [72, 1096, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n32
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n33
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n33
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n33
def ms35 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 144, 264, 40, 1153]
theorem n35 : Done ms35 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok35
def ms36 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 144, 264, 40]
theorem n36 : Done ms36 := by
  apply Done.branch 0 7 [129, 1153, 2177, 4225] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n34
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n35
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n35
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n35
def ms37 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 144, 264, 1064]
theorem n37 : Done ms37 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok37
def ms38 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 144, 264]
theorem n38 : Done ms38 := by
  apply Done.branch 3 5 [40, 1064, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n36
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n37
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n37
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n37
def ms39 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 144, 1288]
theorem n39 : Done ms39 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok39
def ms40 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 144]
theorem n40 : Done ms40 := by
  apply Done.branch 3 8 [264, 1288, 2312, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n38
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n39
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n39
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n39
def ms41 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 1168, 257]
theorem n41 : Done ms41 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok41
def ms42 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 1168, 769]
theorem n42 : Done ms42 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok42
def ms43 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 1168, 2305]
theorem n43 : Done ms43 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok43
def ms44 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648, 1168]
theorem n44 : Done ms44 := by
  apply Done.branch 0 8 [257, 769, 1281, 2305, 4353] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n41
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n42
  · exact Done.rename 0xcb9a876534210 (by decide +kernel) n42
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n43
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n43
def ms45 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68, 648]
theorem n45 : Done ms45 := by
  apply Done.branch 4 7 [144, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n40
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n44
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n44
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n44
def ms46 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 68]
theorem n46 : Done ms46 := by
  apply Done.branch 3 7 [136, 648, 1160, 2184, 4232] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n31
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n45
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n45
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n45
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n45
def ms47 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260, 36, 65, 136]
theorem n47 : Done ms47 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok47
def ms48 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260, 36, 65, 648]
theorem n48 : Done ms48 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok48
def ms49 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260, 36, 65, 1160]
theorem n49 : Done ms49 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok49
def ms50 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260, 36, 65]
theorem n50 : Done ms50 := by
  apply Done.branch 3 7 [136, 648, 1160, 2184, 4232] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n47
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n48
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n49
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n49
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n49
def ms51 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260, 36, 1089]
theorem n51 : Done ms51 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok51
def ms52 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260, 36]
theorem n52 : Done ms52 := by
  apply Done.branch 0 6 [65, 1089, 2113, 4161] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n50
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n51
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n51
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n51
def ms53 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260, 1060, 513]
theorem n53 : Done ms53 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok53
def ms54 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260, 1060, 641]
theorem n54 : Done ms54 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok54
def ms55 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260, 1060]
theorem n55 : Done ms55 := by
  apply Done.branch 0 9 [513, 641, 769] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n53
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n54
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n54
def ms56 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 260]
theorem n56 : Done ms56 := by
  apply Done.branch 2 5 [36, 1060, 2084, 4132] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n52
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n55
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n55
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n55
def ms57 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80, 1284]
theorem n57 : Done ms57 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok57
def ms58 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 80]
theorem n58 : Done ms58 := by
  apply Done.branch 2 8 [260, 1284, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n56
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n57
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n57
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n57
def ms59 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 1104, 272]
theorem n59 : Done ms59 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok59
def ms60 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 1104, 784]
theorem n60 : Done ms60 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok60
def ms61 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 1104, 2320]
theorem n61 : Done ms61 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok61
def ms62 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132, 1104]
theorem n62 : Done ms62 := by
  apply Done.branch 4 8 [272, 784, 2320, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n59
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n60
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n61
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n61
def ms63 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 17, 33, 580, 72, 132]
theorem n63 : Done ms63 := by
  apply Done.branch 4 6 [80, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n58
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n62
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n62
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n62
end EFLPairProof19
