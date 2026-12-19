module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.Words18.Part0000
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms0 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 72, 144, 288, 66]
theorem n0 : Done ms0 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok0
def ms1 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 72, 144, 288, 578]
theorem n1 : Done ms1 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok1
def ms2 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 72, 144, 288]
theorem n2 : Done ms2 := by
  apply Done.branch 1 6 [66, 578, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n0
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n1
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n1
def ms3 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 72, 144, 800]
theorem n3 : Done ms3 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok3
def ms4 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 72, 144]
theorem n4 : Done ms4 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n3
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n3
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n3
def ms5 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 72, 656]
theorem n5 : Done ms5 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok5
def ms6 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 72]
theorem n6 : Done ms6 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n4
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n5
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n5
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n5
def ms7 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 584, 80]
theorem n7 : Done ms7 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok7
def ms8 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 584, 1104]
theorem n8 : Done ms8 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok8
def ms9 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260, 584]
theorem n9 : Done ms9 := by
  apply Done.branch 4 6 [80, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n7
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n8
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n8
def ms10 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 260]
theorem n10 : Done ms10 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n6
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n9
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n9
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n9
def ms11 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 772, 264, 1032]
theorem n11 : Done ms11 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok11
def ms12 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 772, 264, 1096]
theorem n12 : Done ms12 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok12
def ms13 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 772, 264]
theorem n13 : Done ms13 := by
  apply Done.branch 3 10 [1032, 1096, 1160] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n11
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n12
  · exact Done.rename 0xcba9867453201 (by decide +kernel) n12
def ms14 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 772, 1288]
theorem n14 : Done ms14 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok14
def ms15 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130, 772]
theorem n15 : Done ms15 := by
  apply Done.branch 3 8 [264, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n13
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n14
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n14
def ms16 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 130]
theorem n16 : Done ms16 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n10
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n15
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n15
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n15
def ms17 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 642, 132, 258, 136]
theorem n17 : Done ms17 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok17
def ms18 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 642, 132, 258, 1160]
theorem n18 : Done ms18 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok18
def ms19 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 642, 132, 258]
theorem n19 : Done ms19 := by
  apply Done.branch 3 7 [136, 1160, 2184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n17
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n18
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n18
def ms20 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 642, 132, 1282]
theorem n20 : Done ms20 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok20
def ms21 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 642, 132]
theorem n21 : Done ms21 := by
  apply Done.branch 1 8 [258, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n19
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n20
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n20
def ms22 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 642, 1156]
theorem n22 : Done ms22 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok22
def ms23 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65, 642]
theorem n23 : Done ms23 := by
  apply Done.branch 2 7 [132, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n21
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n22
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n22
def ms24 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 65]
theorem n24 : Done ms24 := by
  apply Done.branch 1 7 [130, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n16
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n23
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n23
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n23
def ms25 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 577, 66, 1026, 516, 2049]
theorem n25 : Done ms25 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok25
def ms26 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 577, 66, 1026, 516, 2177]
theorem n26 : Done ms26 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok26
def ms27 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 577, 66, 1026, 516]
theorem n27 : Done ms27 := by
  apply Done.branch 0 11 [2049, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n25
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n26
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n26
def ms28 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 577, 66, 1026, 644]
theorem n28 : Done ms28 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok28
def ms29 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 577, 66, 1026]
theorem n29 : Done ms29 := by
  apply Done.branch 2 9 [516, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n27
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n28
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n28
def ms30 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 577, 66, 1154]
theorem n30 : Done ms30 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok30
def ms31 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 577, 66]
theorem n31 : Done ms31 := by
  apply Done.branch 1 10 [1026, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n29
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n30
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n30
def ms32 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 577, 1090]
theorem n32 : Done ms32 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok32
def ms33 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33, 577]
theorem n33 : Done ms33 := by
  apply Done.branch 1 6 [66, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n31
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n32
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n32
def ms34 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 33]
theorem n34 : Done ms34 := by
  apply Done.branch 0 6 [65, 577, 1089, 2113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n24
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n33
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n33
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n33
def ms35 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 97, 130, 260, 136, 272]
theorem n35 : Done ms35 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok35
def ms36 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 97, 130, 260, 136, 784]
theorem n36 : Done ms36 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok36
def ms37 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 97, 130, 260, 136]
theorem n37 : Done ms37 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n35
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n36
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n36
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n36
def ms38 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 97, 130, 260, 648]
theorem n38 : Done ms38 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok38
def ms39 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 97, 130, 260]
theorem n39 : Done ms39 := by
  apply Done.branch 3 7 [136, 648, 1160, 2184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n37
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n38
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n38
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n38
def ms40 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 97, 130, 772]
theorem n40 : Done ms40 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok40
def ms41 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 97, 130]
theorem n41 : Done ms41 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n39
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n40
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n40
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n40
def ms42 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 97, 642]
theorem n42 : Done ms42 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok42
def ms43 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18, 97]
theorem n43 : Done ms43 := by
  apply Done.branch 1 7 [130, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n41
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n42
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n42
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n42
def ms44 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 18]
theorem n44 : Done ms44 := by
  apply Done.branch 0 5 [33, 97, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n34
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n43
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n43
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n43
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n43
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n43
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n43
def ms45 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 97, 132, 264]
theorem n45 : Done ms45 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok45
def ms46 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 97, 132, 776]
theorem n46 : Done ms46 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok46
def ms47 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 97, 132]
theorem n47 : Done ms47 := by
  apply Done.branch 3 8 [264, 776, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n45
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n46
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n46
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n46
def ms48 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 97, 644]
theorem n48 : Done ms48 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok48
def ms49 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 97]
theorem n49 : Done ms49 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n47
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n48
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n48
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n48
def ms50 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 161, 260, 264]
theorem n50 : Done ms50 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok50
def ms51 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 161, 260, 776]
theorem n51 : Done ms51 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok51
def ms52 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 161, 260]
theorem n52 : Done ms52 := by
  apply Done.branch 3 8 [264, 776, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n50
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n51
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n51
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n51
def ms53 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 161, 772]
theorem n53 : Done ms53 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok53
def ms54 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 161]
theorem n54 : Done ms54 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n52
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n53
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n53
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n53
def ms55 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 545, 129, 288]
theorem n55 : Done ms55 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok55
def ms56 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 545, 129, 1312]
theorem n56 : Done ms56 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok56
def ms57 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 545, 129]
theorem n57 : Done ms57 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n55
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n56
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n56
def ms58 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 545, 1153]
theorem n58 : Done ms58 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok58
def ms59 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82, 545]
theorem n59 : Done ms59 := by
  apply Done.branch 0 7 [129, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n57
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n58
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n58
def ms60 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9, 82]
theorem n60 : Done ms60 := by
  apply Done.branch 0 5 [33, 97, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n43
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n49
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n54
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n54
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n59
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n59
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n59
def ms61 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 9]
theorem n61 : Done ms61 := by
  apply Done.branch 1 4 [18, 82, 146, 274, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n44
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n60
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n60
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n60
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n60
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n60
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n60
def ms62 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 130, 260, 144, 288]
theorem n62 : Done ms62 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok62
def ms63 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 6, 73, 18, 33, 130, 260, 144, 800]
theorem n63 : Done ms63 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok63
end EFLPairProof18
