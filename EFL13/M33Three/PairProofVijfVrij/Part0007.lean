module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0006
public import EFL13.M33Three.WordsVijfVrij.Part0003
public import EFL13.M33Three.WordsVijfVrij.Part0004
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms448 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1104, 580]
theorem n448 : Done ms448 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok448
def ms449 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1104]
theorem n449 : Done ms449 := by
  apply Done.branch 6 9 [576, 580, 584] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n447
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n448
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n448
def ms450 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514]
theorem n450 : Done ms450 := by
  apply Done.branch 4 10 [1040, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n443
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n449
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n449
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n449
def ms451 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 578, 4128, 4112]
theorem n451 : Done ms451 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok451
def ms452 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 578, 4128, 4176]
theorem n452 : Done ms452 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok452
def ms453 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 578, 4128, 4240]
theorem n453 : Done ms453 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok453
def ms454 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 578, 4128]
theorem n454 : Done ms454 := by
  apply Done.branch 4 12 [4112, 4176, 4240, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n451
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n452
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n453
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n453
def ms455 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 578, 4132]
theorem n455 : Done ms455 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok455
def ms456 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 578, 4144]
theorem n456 : Done ms456 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok456
def ms457 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 578]
theorem n457 : Done ms457 := by
  apply Done.branch 5 12 [4128, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n454
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n455
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n455
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n456
def ms458 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032]
theorem n458 : Done ms458 := by
  apply Done.branch 1 9 [514, 578, 642, 770] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n450
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n457
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n457
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n457
def ms459 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1096, 130, 260]
theorem n459 : Done ms459 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok459
def ms460 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1096, 130, 772]
theorem n460 : Done ms460 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok460
def ms461 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1096, 130, 2308]
theorem n461 : Done ms461 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok461
def ms462 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1096, 130]
theorem n462 : Done ms462 := by
  apply Done.branch 2 8 [260, 772, 4356, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n459
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n460
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n460
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n461
def ms463 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1096, 642]
theorem n463 : Done ms463 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok463
def ms464 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1096]
theorem n464 : Done ms464 := by
  apply Done.branch 1 7 [130, 642, 4226] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n462
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n463
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n463
def ms465 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050]
theorem n465 : Done ms465 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n458
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n464
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n464
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n464
def ms466 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68, 576, 514, 4160, 2056]
theorem n466 : Done ms466 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok466
def ms467 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68, 576, 514, 4160, 2088]
theorem n467 : Done ms467 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok467
def ms468 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68, 576, 514, 4160, 2184]
theorem n468 : Done ms468 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok468
def ms469 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68, 576, 514, 4160]
theorem n469 : Done ms469 := by
  apply Done.branch 3 11 [2056, 2088, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n466
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n467
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n468
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n468
def ms470 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68, 576, 514, 4168]
theorem n470 : Done ms470 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok470
def ms471 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68, 576, 514]
theorem n471 : Done ms471 := by
  apply Done.branch 6 12 [4160, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n469
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n470
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n470
def ms472 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68, 576, 642]
theorem n472 : Done ms472 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok472
def ms473 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68, 576]
theorem n473 : Done ms473 := by
  apply Done.branch 1 9 [514, 642, 770] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n471
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n472
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n472
def ms474 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68, 584]
theorem n474 : Done ms474 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok474
def ms475 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 68]
theorem n475 : Done ms475 := by
  apply Done.branch 6 9 [576, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n473
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n474
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n474
def ms476 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114, 580]
theorem n476 : Done ms476 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok476
def ms477 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2114]
theorem n477 : Done ms477 := by
  apply Done.branch 2 6 [68, 580, 4164] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n475
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n476
  · exact Done.rename 0x9bac876543210 (by decide +kernel) n476
def ms478 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028]
theorem n478 : Done ms478 := by
  apply Done.branch 1 11 [2050, 2114, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n465
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n477
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n477
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n477
def ms479 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1092, 2088]
theorem n479 : Done ms479 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok479
def ms480 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1092, 2184]
theorem n480 : Done ms480 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok480
def ms481 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1092]
theorem n481 : Done ms481 := by
  apply Done.branch 3 11 [2056, 2088, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876541320 (by decide +kernel) n434
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n479
  · exact Done.rename 0xcba9875643120 (by decide +kernel) n479
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n480
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n480
def ms482 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058]
theorem n482 : Done ms482 := by
  apply Done.branch 2 10 [1028, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n478
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n481
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n481
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n481
def ms483 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609]
theorem n483 : Done ms483 := by
  apply Done.branch 1 10 [1026, 1058, 1090, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n436
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n482
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n482
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n482
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n482
def ms484 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1152, 2112, 4352, 576]
theorem n484 : Done ms484 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok484
def ms485 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1152, 2112, 4352, 577]
theorem n485 : Done ms485 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok485
def ms486 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1152, 2112, 4352]
theorem n486 : Done ms486 := by
  apply Done.branch 6 9 [576, 577, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n484
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n485
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n485
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n485
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n485
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n485
def ms487 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1152, 2112, 4353]
theorem n487 : Done ms487 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok487
def ms488 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1152, 2112]
theorem n488 : Done ms488 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n486
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n487
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n487
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n487
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n487
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n487
def ms489 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1152, 2113, 2304]
theorem n489 : Done ms489 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok489
def ms490 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1152, 2113, 2306]
theorem n490 : Done ms490 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok490
def ms491 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1152, 2113]
theorem n491 : Done ms491 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n489
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n490
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n490
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n490
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n490
def ms492 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1152]
theorem n492 : Done ms492 := by
  apply Done.branch 6 11 [2112, 2113, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n488
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n491
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n491
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n491
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n491
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n491
def ms493 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1153, 1280, 4224]
theorem n493 : Done ms493 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok493
def ms494 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1153, 1280, 4226]
theorem n494 : Done ms494 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok494
def ms495 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1153, 1280]
theorem n495 : Done ms495 := by
  apply Done.branch 7 12 [4224, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n493
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n494
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n494
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n494
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n494
def ms496 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1153, 1282]
theorem n496 : Done ms496 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok496
def ms497 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768, 1153]
theorem n497 : Done ms497 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n495
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n496
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n496
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n496
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n496
def ms498 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 768]
theorem n498 : Done ms498 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n492
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n497
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n497
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n497
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n497
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n497
def ms499 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 769, 1280, 576, 2304]
theorem n499 : Done ms499 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok499
def ms500 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 769, 1280, 576, 2306]
theorem n500 : Done ms500 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok500
def ms501 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 769, 1280, 576]
theorem n501 : Done ms501 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n499
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n500
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n500
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n500
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n500
def ms502 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 769, 1280, 578]
theorem n502 : Done ms502 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok502
def ms503 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 769, 1280]
theorem n503 : Done ms503 := by
  apply Done.branch 6 9 [576, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n501
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n502
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n502
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n502
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n502
def ms504 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 769, 1282, 2304]
theorem n504 : Done ms504 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok504
def ms505 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 769, 1282, 2308]
theorem n505 : Done ms505 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok505
def ms506 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 769, 1282]
theorem n506 : Done ms506 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n504
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n505
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n505
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n505
def ms507 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176, 769]
theorem n507 : Done ms507 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n503
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n506
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n506
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n506
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n506
def ms508 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2176]
theorem n508 : Done ms508 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n498
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n507
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n507
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n507
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n507
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n507
def ms509 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2304, 640, 1152, 2112]
theorem n509 : Done ms509 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok509
def ms510 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2304, 640, 1152, 2114]
theorem n510 : Done ms510 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok510
def ms511 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4640, 1088, 2177, 2304, 640, 1152]
theorem n511 : Done ms511 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n509
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n510
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n510
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n510
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n510
end EFLPairProofVijfVrij
