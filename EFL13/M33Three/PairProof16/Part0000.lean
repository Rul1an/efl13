module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.Words16.Part0000
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms0 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 640, 1280, 2049, 514]
theorem n0 : Done ms0 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok0
def ms1 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 640, 1280, 2049, 518]
theorem n1 : Done ms1 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok1
def ms2 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 640, 1280, 2049]
theorem n2 : Done ms2 := by
  apply Done.branch 1 9 [514, 518, 522, 530, 546] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n0
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n1
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n1
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n1
def ms3 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 640, 1280, 2053]
theorem n3 : Done ms3 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok3
def ms4 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 640, 1280]
theorem n4 : Done ms4 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n3
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n3
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n3
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n3
def ms5 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 640, 1284, 2304]
theorem n5 : Done ms5 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok5
def ms6 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 640, 1284, 2312]
theorem n6 : Done ms6 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok6
def ms7 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 640, 1284]
theorem n7 : Done ms7 := by
  apply Done.branch 8 11 [2304, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n5
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n6
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n6
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n6
def ms8 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 640]
theorem n8 : Done ms8 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n4
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n7
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n7
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n7
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n7
def ms9 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 644, 768, 1152]
theorem n9 : Done ms9 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok9
def ms10 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 644, 768, 1160]
theorem n10 : Done ms10 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok10
def ms11 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 644, 768]
theorem n11 : Done ms11 := by
  apply Done.branch 7 10 [1152, 1160, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n9
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n10
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n10
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n10
def ms12 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 644, 776]
theorem n12 : Done ms12 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok12
def ms13 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112, 644]
theorem n13 : Done ms13 := by
  apply Done.branch 8 9 [768, 776, 784, 800] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n11
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n12
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n12
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n12
def ms14 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2112]
theorem n14 : Done ms14 := by
  apply Done.branch 7 9 [640, 644, 648, 656, 672] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n8
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n13
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n13
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n13
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n13
def ms15 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2116, 2176, 576, 2304]
theorem n15 : Done ms15 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok15
def ms16 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2116, 2176, 576, 2312]
theorem n16 : Done ms16 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok16
def ms17 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2116, 2176, 576]
theorem n17 : Done ms17 := by
  apply Done.branch 8 11 [2304, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n15
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n16
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n16
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n16
def ms18 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2116, 2176, 584]
theorem n18 : Done ms18 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok18
def ms19 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2116, 2176]
theorem n19 : Done ms19 := by
  apply Done.branch 6 9 [576, 584, 592, 608] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n17
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n18
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n18
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n18
def ms20 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2116, 2184]
theorem n20 : Done ms20 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok20
def ms21 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026, 2116]
theorem n21 : Done ms21 := by
  apply Done.branch 7 11 [2176, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n19
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n20
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n20
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n20
def ms22 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1026]
theorem n22 : Done ms22 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n14
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n21
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n21
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n21
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n21
def ms23 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1088, 2050, 1152, 514, 1280]
theorem n23 : Done ms23 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok23
def ms24 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1088, 2050, 1152, 514, 1288]
theorem n24 : Done ms24 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok24
def ms25 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1088, 2050, 1152, 514]
theorem n25 : Done ms25 := by
  apply Done.branch 8 10 [1280, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n23
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n24
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n24
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n24
def ms26 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1088, 2050, 1152, 522]
theorem n26 : Done ms26 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok26
def ms27 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1088, 2050, 1152]
theorem n27 : Done ms27 := by
  apply Done.branch 1 9 [514, 522, 530, 546] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n25
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n26
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n26
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n26
def ms28 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1088, 2050, 1160]
theorem n28 : Done ms28 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok28
def ms29 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1088, 2050]
theorem n29 : Done ms29 := by
  apply Done.branch 7 10 [1152, 1160, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n27
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n28
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n28
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n28
def ms30 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1088, 2058]
theorem n30 : Done ms30 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok30
def ms31 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1088]
theorem n31 : Done ms31 := by
  apply Done.branch 1 11 [2050, 2058, 2066, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n29
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n30
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n30
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n30
def ms32 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1096, 1152]
theorem n32 : Done ms32 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok32
def ms33 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1096, 1168]
theorem n33 : Done ms33 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok33
def ms34 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030, 1096]
theorem n34 : Done ms34 := by
  apply Done.branch 7 10 [1152, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n32
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n33
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n33
def ms35 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513, 1030]
theorem n35 : Done ms35 := by
  apply Done.branch 6 10 [1088, 1096, 1104, 1120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n31
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n34
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n34
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n34
def ms36 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 513]
theorem n36 : Done ms36 := by
  apply Done.branch 1 10 [1026, 1030, 1034, 1042, 1058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n22
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n35
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n35
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n35
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n35
def ms37 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 520, 528, 1056, 2052]
theorem n37 : Done ms37 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok37
def ms38 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 520, 528, 1056, 2054]
theorem n38 : Done ms38 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok38
def ms39 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 520, 528, 1056, 2116]
theorem n39 : Done ms39 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok39
def ms40 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 520, 528, 1056]
theorem n40 : Done ms40 := by
  apply Done.branch 2 11 [2052, 2054, 2116, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n37
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n38
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n39
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n39
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n39
def ms41 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 520, 528, 1058]
theorem n41 : Done ms41 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok41
def ms42 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 520, 528, 1120]
theorem n42 : Done ms42 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok42
def ms43 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 520, 528]
theorem n43 : Done ms43 := by
  apply Done.branch 5 10 [1056, 1058, 1120, 1184, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n40
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n41
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n42
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n42
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n42
def ms44 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 520, 592]
theorem n44 : Done ms44 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok44
def ms45 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 520]
theorem n45 : Done ms45 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n43
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n44
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n44
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n44
def ms46 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 584, 656]
theorem n46 : Done ms46 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok46
def ms47 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025, 584]
theorem n47 : Done ms47 := by
  apply Done.branch 4 9 [528, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n44
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n46
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n46
def ms48 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1025]
theorem n48 : Done ms48 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n45
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n47
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n47
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n47
def ms49 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1033, 528, 544]
theorem n49 : Done ms49 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok49
def ms50 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1033, 528, 608]
theorem n50 : Done ms50 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok50
def ms51 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1033, 528]
theorem n51 : Done ms51 := by
  apply Done.branch 5 9 [544, 608, 672, 800] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n49
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n50
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n50
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n50
def ms52 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1033, 592]
theorem n52 : Done ms52 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok52
def ms53 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514, 1033]
theorem n53 : Done ms53 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n51
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n52
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n52
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n52
def ms54 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 514]
theorem n54 : Done ms54 := by
  apply Done.branch 0 10 [1025, 1033, 1041, 1057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n48
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n53
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n53
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n53
def ms55 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 522, 1040]
theorem n55 : Done ms55 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok55
def ms56 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 522, 1041]
theorem n56 : Done ms56 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok56
def ms57 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 522, 1104]
theorem n57 : Done ms57 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok57
def ms58 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517, 522]
theorem n58 : Done ms58 := by
  apply Done.branch 4 10 [1040, 1041, 1042, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n55
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n56
  · exact Done.rename 0xcba9876542301 (by decide +kernel) n56
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n57
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n57
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n57
def ms59 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258, 517]
theorem n59 : Done ms59 := by
  apply Done.branch 1 9 [514, 522, 530, 546] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n54
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n58
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n58
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n58
def ms60 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 258]
theorem n60 : Done ms60 := by
  apply Done.branch 0 9 [513, 517, 521, 529, 545] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n36
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n59
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n59
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n59
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n59
def ms61 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 160, 10, 17, 96, 132]
theorem n61 : Done ms61 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok61
def ms62 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 160, 10, 17, 96, 644]
theorem n62 : Done ms62 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok62
def ms63 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 129, 262, 9, 80, 160, 10, 17, 96]
theorem n63 : Done ms63 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n61
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n62
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n62
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n62
end EFLPairProof16
