module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.WordsVijfVrij.Part0000
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms0 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2304, 4224, 640, 1280]
theorem n0 : Done ms0 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok0
def ms1 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2304, 4224, 640, 1281]
theorem n1 : Done ms1 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok1
def ms2 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2304, 4224, 640]
theorem n2 : Done ms2 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n0
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n1
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n1
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n1
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n1
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n1
def ms3 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2304, 4224, 641]
theorem n3 : Done ms3 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok3
def ms4 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2304, 4224]
theorem n4 : Done ms4 := by
  apply Done.branch 7 9 [640, 641, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n2
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n3
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n3
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n3
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n3
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n3
def ms5 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2304, 4225, 640]
theorem n5 : Done ms5 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok5
def ms6 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2304, 4225, 642]
theorem n6 : Done ms6 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok6
def ms7 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2304, 4225]
theorem n7 : Done ms7 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n5
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n6
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n6
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n6
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n6
def ms8 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2304]
theorem n8 : Done ms8 := by
  apply Done.branch 7 12 [4224, 4225, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n4
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n7
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n7
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n7
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n7
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n7
def ms9 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2305, 768, 2080]
theorem n9 : Done ms9 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok9
def ms10 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2305, 768, 2082]
theorem n10 : Done ms10 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok10
def ms11 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2305, 768]
theorem n11 : Done ms11 := by
  apply Done.branch 5 11 [2080, 2082, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n9
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n10
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n10
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n10
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n10
def ms12 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2305, 770]
theorem n12 : Done ms12 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok12
def ms13 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056, 2305]
theorem n13 : Done ms13 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n11
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n12
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n12
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n12
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n12
def ms14 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1056]
theorem n14 : Done ms14 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n8
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n13
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n13
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n13
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n13
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n13
def ms15 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1057, 1152, 2080, 1280]
theorem n15 : Done ms15 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok15
def ms16 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1057, 1152, 2080, 1282]
theorem n16 : Done ms16 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok16
def ms17 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1057, 1152, 2080]
theorem n17 : Done ms17 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n15
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n16
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n16
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n16
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n16
def ms18 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1057, 1152, 2082]
theorem n18 : Done ms18 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok18
def ms19 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1057, 1152]
theorem n19 : Done ms19 := by
  apply Done.branch 5 11 [2080, 2082, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n17
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n18
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n18
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n18
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n18
def ms20 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1057, 1154]
theorem n20 : Done ms20 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok20
def ms21 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576, 1057]
theorem n21 : Done ms21 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n19
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n20
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n20
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n20
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n20
def ms22 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 576]
theorem n22 : Done ms22 := by
  apply Done.branch 5 10 [1056, 1057, 1058, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n14
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n21
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n21
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n21
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n21
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n21
def ms23 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4160, 1056]
theorem n23 : Done ms23 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok23
def ms24 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4160, 1057]
theorem n24 : Done ms24 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok24
def ms25 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4160, 1058]
theorem n25 : Done ms25 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok25
def ms26 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4160]
theorem n26 : Done ms26 := by
  apply Done.branch 5 10 [1056, 1057, 1058, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n23
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n24
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n25
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n25
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n25
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n25
def ms27 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2112, 768, 4162]
theorem n27 : Done ms27 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok27
def ms28 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2112, 768]
theorem n28 : Done ms28 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n26
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n27
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n27
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n27
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n27
def ms29 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2112, 770]
theorem n29 : Done ms29 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok29
def ms30 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2112]
theorem n30 : Done ms30 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n28
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n29
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n29
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n29
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n29
def ms31 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2114, 4160, 2080]
theorem n31 : Done ms31 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok31
def ms32 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2114, 4160, 2081]
theorem n32 : Done ms32 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok32
def ms33 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2114, 4160, 2084]
theorem n33 : Done ms33 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok33
def ms34 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2114, 4160]
theorem n34 : Done ms34 := by
  apply Done.branch 5 11 [2080, 2081, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n31
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n32
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n33
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n33
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n33
def ms35 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2114, 4164]
theorem n35 : Done ms35 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok35
def ms36 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640, 2114]
theorem n36 : Done ms36 := by
  apply Done.branch 6 12 [4160, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n34
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n35
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n35
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n35
def ms37 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 640]
theorem n37 : Done ms37 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n30
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n36
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n36
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n36
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n36
def ms38 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 642, 4128, 36]
theorem n38 : Done ms38 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok38
def ms39 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 642, 4128, 1060]
theorem n39 : Done ms39 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok39
def ms40 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 642, 4128]
theorem n40 : Done ms40 := by
  apply Done.branch 2 5 [36, 1060, 2084] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n38
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n39
  · exact Done.rename 0xcab9867543201 (by decide +kernel) n39
def ms41 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 642, 4129]
theorem n41 : Done ms41 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok41
def ms42 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 642, 4132]
theorem n42 : Done ms42 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok42
def ms43 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577, 642]
theorem n43 : Done ms43 := by
  apply Done.branch 5 12 [4128, 4129, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n40
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n41
  · exact Done.rename 0xcab9867543201 (by decide +kernel) n41
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n42
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n42
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n42
def ms44 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352, 577]
theorem n44 : Done ms44 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n37
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n43
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n43
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n43
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n43
def ms45 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4352]
theorem n45 : Done ms45 := by
  apply Done.branch 6 9 [576, 577, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n22
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n44
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n44
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n44
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n44
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n44
def ms46 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 768, 4130, 1152]
theorem n46 : Done ms46 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok46
def ms47 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 768, 4130, 1153]
theorem n47 : Done ms47 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok47
def ms48 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 768, 4130, 1156]
theorem n48 : Done ms48 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok48
def ms49 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 768, 4130]
theorem n49 : Done ms49 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n46
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n47
  · exact Done.rename 0xcba9576843201 (by decide +kernel) n47
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n48
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n48
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n48
def ms50 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 768]
theorem n50 : Done ms50 := by
  apply Done.branch 5 12 [4128, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xacb9587643210 (by decide +kernel) n21
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n49
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n49
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n49
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n49
def ms51 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1280, 2304, 4128]
theorem n51 : Done ms51 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok51
def ms52 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1280, 2304, 4130]
theorem n52 : Done ms52 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok52
def ms53 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1280, 2304, 4132]
theorem n53 : Done ms53 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok53
def ms54 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1280, 2304]
theorem n54 : Done ms54 := by
  apply Done.branch 5 12 [4128, 4130, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n51
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n52
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n53
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n53
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n53
def ms55 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1280, 2308, 1032]
theorem n55 : Done ms55 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok55
def ms56 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1280, 2308, 1064]
theorem n56 : Done ms56 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok56
def ms57 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1280, 2308]
theorem n57 : Done ms57 := by
  apply Done.branch 3 10 [1032, 1064, 1160] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n55
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n56
  · exact Done.rename 0xc9ab856743120 (by decide +kernel) n56
def ms58 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1280]
theorem n58 : Done ms58 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n54
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n57
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n57
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n57
def ms59 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1284, 2049]
theorem n59 : Done ms59 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok59
def ms60 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1284, 2081]
theorem n60 : Done ms60 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok60
def ms61 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770, 1284]
theorem n61 : Done ms61 := by
  apply Done.branch 0 11 [2049, 2081, 2113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n59
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n60
  · exact Done.rename 0xcb9a875643120 (by decide +kernel) n60
def ms62 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353, 770]
theorem n62 : Done ms62 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n58
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n61
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n61
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n61
def ms63 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1088, 2176, 4353]
theorem n63 : Done ms63 := by
  apply Done.branch 8 9 [768, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n50
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n62
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n62
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n62
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n62
end EFLPairProofVijfVrij
