module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0005
public import EFL13.M33Three.PairProofVijfVrij.Part0007
public import EFL13.M33Three.WordsVijfVrij.Part0004
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms512 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2304, 640, 1154]
theorem n512 : Done ms512 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok512
def ms513 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2304, 640]
theorem n513 : Done ms513 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n511
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n512
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n512
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n512
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n512
def ms514 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2304]
theorem n514 : Done ms514 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n513
  · exact Done.rename 0xcab9687543201 (by decide +kernel) n506
  · exact Done.rename 0xcab9687543021 (by decide +kernel) n506
  · exact Done.rename 0xcab9687540321 (by decide +kernel) n506
  · exact Done.rename 0xcab9687504321 (by decide +kernel) n506
def ms515 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2306, 576]
theorem n515 : Done ms515 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok515
def ms516 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2306, 577]
theorem n516 : Done ms516 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok516
def ms517 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2306, 580]
theorem n517 : Done ms517 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok517
def ms518 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2306]
theorem n518 : Done ms518 := by
  apply Done.branch 6 9 [576, 577, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n515
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n516
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n516
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n517
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n517
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n517
def ms519 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177]
theorem n519 : Done ms519 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n514
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n518
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n518
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n518
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n518
def ms520 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088]
theorem n520 : Done ms520 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n508
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n519
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n519
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n519
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n519
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n519
def ms521 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1280, 576, 4160, 2176]
theorem n521 : Done ms521 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok521
def ms522 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1280, 576, 4160, 2177]
theorem n522 : Done ms522 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok522
def ms523 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1280, 576, 4160, 2178]
theorem n523 : Done ms523 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok523
def ms524 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1280, 576, 4160]
theorem n524 : Done ms524 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n521
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n522
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n523
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n523
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n523
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n523
def ms525 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1280, 576, 4162]
theorem n525 : Done ms525 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok525
def ms526 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1280, 576]
theorem n526 : Done ms526 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n524
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n525
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n525
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n525
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n525
def ms527 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1280, 578]
theorem n527 : Done ms527 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok527
def ms528 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1280]
theorem n528 : Done ms528 := by
  apply Done.branch 6 9 [576, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n526
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n527
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n527
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n527
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n527
def ms529 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1282, 2304]
theorem n529 : Done ms529 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok529
def ms530 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1282, 2305]
theorem n530 : Done ms530 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok530
def ms531 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1282, 2308]
theorem n531 : Done ms531 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok531
def ms532 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112, 1282]
theorem n532 : Done ms532 := by
  apply Done.branch 8 11 [2304, 2305, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n529
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n530
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n531
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n531
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n531
def ms533 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2112]
theorem n533 : Done ms533 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n528
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n532
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n532
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n532
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n532
def ms534 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2114, 576, 2305]
theorem n534 : Done ms534 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok534
def ms535 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2114, 576, 2308]
theorem n535 : Done ms535 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok535
def ms536 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2114, 576]
theorem n536 : Done ms536 := by
  apply Done.branch 8 11 [2304, 2305, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n512
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n534
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n535
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n535
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n535
def ms537 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2114, 580]
theorem n537 : Done ms537 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok537
def ms538 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152, 2114]
theorem n538 : Done ms538 := by
  apply Done.branch 6 9 [576, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n536
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n537
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n537
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n537
def ms539 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1152]
theorem n539 : Done ms539 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n533
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n538
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n538
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n538
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n538
def ms540 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1154, 2305]
theorem n540 : Done ms540 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok540
def ms541 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1154, 2308]
theorem n541 : Done ms541 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok541
def ms542 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089, 1154]
theorem n542 : Done ms542 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9687543210 (by decide +kernel) n518
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n540
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n540
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n541
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n541
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n541
def ms543 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1089]
theorem n543 : Done ms543 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n539
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n542
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n542
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n542
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n542
def ms544 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640]
theorem n544 : Done ms544 := by
  apply Done.branch 6 10 [1088, 1089, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n520
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n543
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n543
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n543
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n543
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n543
def ms545 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072]
theorem n545 : Done ms545 := by
  apply Done.branch 9 12 [4608, 4609, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n342
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n483
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n483
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n483
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n483
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n483
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n544
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n544
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n544
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n544
def ms546 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 36, 66, 144]
theorem n546 : Done ms546 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok546
def ms547 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 36, 66, 656]
theorem n547 : Done ms547 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok547
def ms548 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 36, 66]
theorem n548 : Done ms548 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n546
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n547
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n547
  · exact Done.rename 0xb9ca876543210 (by decide +kernel) n547
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n547
def ms549 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 36, 578]
theorem n549 : Done ms549 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok549
def ms550 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 36]
theorem n550 : Done ms550 := by
  apply Done.branch 1 6 [66, 578, 1090, 2114, 4162] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n548
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n549
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n549
  · exact Done.rename 0xb9ca876543210 (by decide +kernel) n549
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n549
def ms551 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 548, 1028, 1056]
theorem n551 : Done ms551 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok551
def ms552 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 548, 1028, 1064]
theorem n552 : Done ms552 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok552
def ms553 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 548, 1028]
theorem n553 : Done ms553 := by
  apply Done.branch 5 10 [1056, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n551
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n552
  · exact Done.rename 0xcba9786534210 (by decide +kernel) n552
def ms554 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 548, 1156]
theorem n554 : Done ms554 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok554
def ms555 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272, 548]
theorem n555 : Done ms555 := by
  apply Done.branch 2 10 [1028, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n553
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n554
  · exact Done.rename 0xcba9786534210 (by decide +kernel) n554
def ms556 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 272]
theorem n556 : Done ms556 := by
  apply Done.branch 2 5 [36, 548, 1060, 2084, 4132] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n550
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n555
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n555
  · exact Done.rename 0xb9ca876543210 (by decide +kernel) n555
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n555
def ms557 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 784, 1040, 1280]
theorem n557 : Done ms557 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok557
def ms558 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 784, 1040, 1282]
theorem n558 : Done ms558 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok558
def ms559 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 784, 1040]
theorem n559 : Done ms559 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n557
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n558
  · exact Done.rename 0xcba9875643120 (by decide +kernel) n558
  · exact Done.rename 0xcba9857641320 (by decide +kernel) n558
def ms560 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 784, 1072]
theorem n560 : Done ms560 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok560
def ms561 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136, 784]
theorem n561 : Done ms561 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n559
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n560
  · exact Done.rename 0xcba9875643120 (by decide +kernel) n560
  · exact Done.rename 0xcba9857641320 (by decide +kernel) n560
def ms562 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 136]
theorem n562 : Done ms562 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n556
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n561
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n561
  · exact Done.rename 0xb9ca876543210 (by decide +kernel) n561
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n561
def ms563 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 144, 1152, 1040, 2176]
theorem n563 : Done ms563 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok563
def ms564 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 144, 1152, 1040, 2178]
theorem n564 : Done ms564 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok564
def ms565 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 144, 1152, 1040]
theorem n565 : Done ms565 := by
  apply Done.branch 7 11 [2176, 2178, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n563
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n564
  · exact Done.rename 0xcba9875643120 (by decide +kernel) n564
def ms566 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 144, 1152, 1072]
theorem n566 : Done ms566 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok566
def ms567 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 144, 1152, 1296]
theorem n567 : Done ms567 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok567
def ms568 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 144, 1152]
theorem n568 : Done ms568 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n565
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n566
  · exact Done.rename 0xcba9875643120 (by decide +kernel) n566
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n567
def ms569 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 144, 1154]
theorem n569 : Done ms569 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok569
def ms570 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 144]
theorem n570 : Done ms570 := by
  apply Done.branch 7 10 [1152, 1154, 1156] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n568
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n569
  · exact Done.rename 0xcba9875643120 (by decide +kernel) n569
def ms571 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 1168]
theorem n571 : Done ms571 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok571
def ms572 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648, 4240]
theorem n572 : Done ms572 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok572
def ms573 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68, 648]
theorem n573 : Done ms573 := by
  apply Done.branch 4 7 [144, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n570
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n571
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n571
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n572
def ms574 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 68]
theorem n574 : Done ms574 := by
  apply Done.branch 3 7 [136, 648, 1160, 2184, 4232] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n562
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n573
  · exact Done.rename 0xbc9a876543210 (by decide +kernel) n573
  · exact Done.rename 0xb9ca876543210 (by decide +kernel) n573
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n573
def ms575 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3073, 4609, 34, 580, 514, 544, 520, 136, 48]
theorem n575 : Done ms575 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok575
end EFLPairProofVijfVrij
