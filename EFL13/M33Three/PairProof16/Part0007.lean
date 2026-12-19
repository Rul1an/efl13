module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0006
public import EFL13.M33Three.Words16.Part0003
public import EFL13.M33Three.Words16.Part0004
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms448 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1092, 1280, 2120]
theorem n448 : Done ms448 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok448
def ms449 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1092, 1280]
theorem n449 : Done ms449 := by
  apply Done.branch 6 11 [2112, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n447
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n448
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n448
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n448
def ms450 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1092, 1288]
theorem n450 : Done ms450 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok450
def ms451 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1092]
theorem n451 : Done ms451 := by
  apply Done.branch 8 10 [1280, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n449
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n450
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n450
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n450
def ms452 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129]
theorem n452 : Done ms452 := by
  apply Done.branch 6 10 [1088, 1092, 1096, 1104, 1120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n446
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n451
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n451
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n451
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n451
def ms453 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1025, 2049, 1152, 6, 66]
theorem n453 : Done ms453 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok453
def ms454 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1025, 2049, 1152, 6, 74]
theorem n454 : Done ms454 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok454
def ms455 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1025, 2049, 1152, 6]
theorem n455 : Done ms455 := by
  apply Done.branch 1 6 [66, 74, 82, 98] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n453
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n454
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n454
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n454
def ms456 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1025, 2049, 1152, 70]
theorem n456 : Done ms456 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok456
def ms457 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1025, 2049, 1152]
theorem n457 : Done ms457 := by
  apply Done.branch 1 2 [6, 70, 262] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n455
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n456
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n456
def ms458 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1025, 2049, 1160]
theorem n458 : Done ms458 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok458
def ms459 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1025, 2049]
theorem n459 : Done ms459 := by
  apply Done.branch 7 10 [1152, 1160, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n457
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n458
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n458
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n458
def ms460 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1025, 2057]
theorem n460 : Done ms460 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok460
def ms461 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1025]
theorem n461 : Done ms461 := by
  apply Done.branch 0 11 [2049, 2057, 2065, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n459
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n460
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n460
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n460
def ms462 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133, 1033]
theorem n462 : Done ms462 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok462
def ms463 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 133]
theorem n463 : Done ms463 := by
  apply Done.branch 0 10 [1025, 1033, 1041, 1057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n461
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n462
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n462
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n462
def ms464 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 1153, 2112, 768]
theorem n464 : Done ms464 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok464
def ms465 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 1153, 2112, 772]
theorem n465 : Done ms465 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok465
def ms466 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 1153, 2112]
theorem n466 : Done ms466 := by
  apply Done.branch 8 9 [768, 772, 776, 784, 800] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n464
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n465
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n465
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n465
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n465
def ms467 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 1153, 2116]
theorem n467 : Done ms467 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok467
def ms468 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 1153]
theorem n468 : Done ms468 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n466
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n467
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n467
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n467
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n467
def ms469 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050]
theorem n469 : Done ms469 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n452
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n463
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n463
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n463
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n463
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n468
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n468
def ms470 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304, 1025, 66, 2049]
theorem n470 : Done ms470 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok470
def ms471 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304, 1025, 66, 2057]
theorem n471 : Done ms471 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok471
def ms472 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304, 1025, 66, 2177]
theorem n472 : Done ms472 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok472
def ms473 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304, 1025, 66]
theorem n473 : Done ms473 := by
  apply Done.branch 0 11 [2049, 2057, 2065, 2081, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n470
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n471
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n471
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n471
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n472
def ms474 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304, 1025, 74]
theorem n474 : Done ms474 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok474
def ms475 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304, 1025]
theorem n475 : Done ms475 := by
  apply Done.branch 1 6 [66, 74, 82, 98] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n473
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n474
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n474
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n474
def ms476 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304, 1029]
theorem n476 : Done ms476 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok476
def ms477 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304, 1033]
theorem n477 : Done ms477 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok477
def ms478 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304, 1153]
theorem n478 : Done ms478 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok478
def ms479 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2304]
theorem n479 : Done ms479 := by
  apply Done.branch 0 10 [1025, 1029, 1033, 1041, 1057, 1153] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n475
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n476
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n477
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n477
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n477
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n478
def ms480 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2312, 2049]
theorem n480 : Done ms480 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok480
def ms481 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2312, 2065]
theorem n481 : Done ms481 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok481
def ms482 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2312, 2177]
theorem n482 : Done ms482 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok482
def ms483 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112, 2312]
theorem n483 : Done ms483 := by
  apply Done.branch 0 11 [2049, 2065, 2081, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n480
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n481
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n481
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n482
def ms484 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2112]
theorem n484 : Done ms484 := by
  apply Done.branch 8 11 [2304, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n479
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n483
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n483
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n483
def ms485 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2120, 2320]
theorem n485 : Done ms485 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok485
def ms486 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054, 2120]
theorem n486 : Done ms486 := by
  apply Done.branch 8 11 [2304, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n483
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n485
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n485
def ms487 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2054]
theorem n487 : Done ms487 := by
  apply Done.branch 6 11 [2112, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n484
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n486
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n486
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n486
def ms488 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2114, 1025, 768, 129]
theorem n488 : Done ms488 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok488
def ms489 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2114, 1025, 768, 133]
theorem n489 : Done ms489 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok489
def ms490 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2114, 1025, 768, 2177]
theorem n490 : Done ms490 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok490
def ms491 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2114, 1025, 768]
theorem n491 : Done ms491 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n488
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n489
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n489
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n489
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n489
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n490
def ms492 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2114, 1025, 772]
theorem n492 : Done ms492 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok492
def ms493 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2114, 1025]
theorem n493 : Done ms493 := by
  apply Done.branch 8 9 [768, 772, 776, 784, 800] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n491
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n492
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n492
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n492
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n492
def ms494 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2114, 1029]
theorem n494 : Done ms494 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok494
def ms495 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2114, 1153]
theorem n495 : Done ms495 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok495
def ms496 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2114]
theorem n496 : Done ms496 := by
  apply Done.branch 0 10 [1025, 1029, 1033, 1041, 1057, 1153] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n493
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n494
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n494
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n494
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n494
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n495
def ms497 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026]
theorem n497 : Done ms497 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082, 2114, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n469
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n487
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n487
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n487
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n487
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n496
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n496
def ms498 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2058, 129, 144]
theorem n498 : Done ms498 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok498
def ms499 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2058, 129, 1168]
theorem n499 : Done ms499 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok499
def ms500 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2058, 129]
theorem n500 : Done ms500 := by
  apply Done.branch 4 7 [144, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n498
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n499
  · exact Done.rename 0xcab9876542310 (by decide +kernel) n499
def ms501 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2058, 133]
theorem n501 : Done ms501 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok501
def ms502 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2058, 145]
theorem n502 : Done ms502 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok502
def ms503 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2058, 1153]
theorem n503 : Done ms503 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok503
def ms504 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2058]
theorem n504 : Done ms504 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n500
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n501
  · exact Done.rename 0xcab9876542310 (by decide +kernel) n501
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n502
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n502
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n503
  · exact Done.rename 0xcab9876542310 (by decide +kernel) n503
def ms505 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2114, 1280, 1025, 1152]
theorem n505 : Done ms505 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok505
def ms506 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2114, 1280, 1025, 1160]
theorem n506 : Done ms506 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok506
def ms507 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2114, 1280, 1025]
theorem n507 : Done ms507 := by
  apply Done.branch 7 10 [1152, 1160, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n505
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n506
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n506
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n506
def ms508 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2114, 1280, 1033]
theorem n508 : Done ms508 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok508
def ms509 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2114, 1280, 1153]
theorem n509 : Done ms509 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok509
def ms510 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2114, 1280]
theorem n510 : Done ms510 := by
  apply Done.branch 0 10 [1025, 1033, 1041, 1057, 1153] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n507
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n508
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n508
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n508
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n509
def ms511 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1030, 2114, 1288]
theorem n511 : Done ms511 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok511
end EFLPairProof16
