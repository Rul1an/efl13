module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0006
public import EFL13.M33Three.Words18.Part0004
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms448 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 642]
theorem n448 : Done ms448 := by
  apply Done.branch 2 7 [132, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n446
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n447
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n447
def ms449 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65]
theorem n449 : Done ms449 := by
  apply Done.branch 1 7 [130, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n445
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n448
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n448
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n448
def ms450 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 577, 66, 1026, 516, 2049]
theorem n450 : Done ms450 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok450
def ms451 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 577, 66, 1026, 516, 2177]
theorem n451 : Done ms451 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok451
def ms452 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 577, 66, 1026, 516]
theorem n452 : Done ms452 := by
  apply Done.branch 0 11 [2049, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n450
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n451
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n451
def ms453 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 577, 66, 1026, 644]
theorem n453 : Done ms453 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok453
def ms454 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 577, 66, 1026]
theorem n454 : Done ms454 := by
  apply Done.branch 2 9 [516, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n452
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n453
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n453
def ms455 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 577, 66, 1154]
theorem n455 : Done ms455 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok455
def ms456 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 577, 66]
theorem n456 : Done ms456 := by
  apply Done.branch 1 10 [1026, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n454
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n455
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n455
def ms457 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 577, 1090]
theorem n457 : Done ms457 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok457
def ms458 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 577]
theorem n458 : Done ms458 := by
  apply Done.branch 1 6 [66, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n456
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n457
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n457
def ms459 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33]
theorem n459 : Done ms459 := by
  apply Done.branch 0 6 [65, 577, 1089, 2113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n449
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n458
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n458
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n458
def ms460 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 97, 130, 260, 136]
theorem n460 : Done ms460 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok460
def ms461 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 97, 130, 260, 648]
theorem n461 : Done ms461 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok461
def ms462 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 97, 130, 260]
theorem n462 : Done ms462 := by
  apply Done.branch 3 7 [136, 648, 1160, 2184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n460
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n461
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n461
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n461
def ms463 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 97, 130, 772]
theorem n463 : Done ms463 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok463
def ms464 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 97, 130]
theorem n464 : Done ms464 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n462
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n463
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n463
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n463
def ms465 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 97, 642]
theorem n465 : Done ms465 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok465
def ms466 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 97]
theorem n466 : Done ms466 := by
  apply Done.branch 1 7 [130, 642, 1154, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n464
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n465
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n465
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n465
def ms467 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18]
theorem n467 : Done ms467 := by
  apply Done.branch 0 5 [33, 97, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n459
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n466
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n466
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n466
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n466
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n466
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n466
def ms468 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 82, 97]
theorem n468 : Done ms468 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok468
def ms469 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 82, 161, 260]
theorem n469 : Done ms469 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok469
def ms470 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 82, 161, 772]
theorem n470 : Done ms470 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok470
def ms471 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 82, 161]
theorem n471 : Done ms471 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n469
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n470
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n470
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n470
def ms472 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 82, 545]
theorem n472 : Done ms472 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok472
def ms473 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 82]
theorem n473 : Done ms473 := by
  apply Done.branch 0 5 [33, 97, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n466
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n468
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n471
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n471
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n472
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n472
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n472
def ms474 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10]
theorem n474 : Done ms474 := by
  apply Done.branch 1 4 [18, 82, 146, 274, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n467
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n473
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n473
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n473
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n473
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n473
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n473
def ms475 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 18, 129, 260, 144]
theorem n475 : Done ms475 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok475
def ms476 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 18, 129, 260, 656]
theorem n476 : Done ms476 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok476
def ms477 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 18, 129, 260]
theorem n477 : Done ms477 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n475
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n476
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n476
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n476
def ms478 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 18, 129, 772]
theorem n478 : Done ms478 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok478
def ms479 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 18, 129]
theorem n479 : Done ms479 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n477
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n478
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n478
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n478
def ms480 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 18, 641]
theorem n480 : Done ms480 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok480
def ms481 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 18]
theorem n481 : Done ms481 := by
  apply Done.branch 0 7 [129, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n479
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n480
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n480
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n480
def ms482 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 146, 257]
theorem n482 : Done ms482 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok482
def ms483 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 146, 769]
theorem n483 : Done ms483 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok483
def ms484 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 146]
theorem n484 : Done ms484 := by
  apply Done.branch 0 8 [257, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n482
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n483
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n483
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n483
def ms485 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 530, 144, 258, 272]
theorem n485 : Done ms485 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok485
def ms486 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 530, 144, 258, 1296]
theorem n486 : Done ms486 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok486
def ms487 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 530, 144, 258]
theorem n487 : Done ms487 := by
  apply Done.branch 4 8 [272, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n485
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n486
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n486
def ms488 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 530, 144, 1282]
theorem n488 : Done ms488 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok488
def ms489 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 530, 144]
theorem n489 : Done ms489 := by
  apply Done.branch 1 8 [258, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n487
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n488
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n488
def ms490 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 530, 1168]
theorem n490 : Done ms490 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok490
def ms491 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33, 530]
theorem n491 : Done ms491 := by
  apply Done.branch 4 7 [144, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n489
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n490
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n490
def ms492 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 33]
theorem n492 : Done ms492 := by
  apply Done.branch 1 4 [18, 146, 274, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n481
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n484
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n484
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n491
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n491
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n491
def ms493 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 97, 18]
theorem n493 : Done ms493 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok493
def ms494 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 97, 146]
theorem n494 : Done ms494 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok494
def ms495 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 97, 530]
theorem n495 : Done ms495 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok495
def ms496 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 97]
theorem n496 : Done ms496 := by
  apply Done.branch 1 4 [18, 146, 274, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n493
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n494
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n494
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n495
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n495
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n495
def ms497 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 161, 260, 80]
theorem n497 : Done ms497 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok497
def ms498 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 161, 260, 592]
theorem n498 : Done ms498 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok498
def ms499 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 161, 260]
theorem n499 : Done ms499 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n497
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n498
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n498
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n498
def ms500 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 161, 772]
theorem n500 : Done ms500 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok500
def ms501 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 161]
theorem n501 : Done ms501 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n499
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n500
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n500
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n500
def ms502 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 545, 129, 288, 144]
theorem n502 : Done ms502 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok502
def ms503 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 545, 129, 288, 146]
theorem n503 : Done ms503 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok503
def ms504 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 545, 129, 288, 656]
theorem n504 : Done ms504 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok504
def ms505 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 545, 129, 288, 1168]
theorem n505 : Done ms505 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok505
def ms506 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 545, 129, 288]
theorem n506 : Done ms506 := by
  apply Done.branch 4 7 [144, 146, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n502
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n503
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n504
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n505
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n505
def ms507 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 545, 129, 1312]
theorem n507 : Done ms507 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok507
def ms508 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 545, 129]
theorem n508 : Done ms508 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n506
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n507
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n507
def ms509 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 545, 1153]
theorem n509 : Done ms509 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok509
def ms510 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74, 545]
theorem n510 : Done ms510 := by
  apply Done.branch 0 7 [129, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n508
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n509
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n509
def ms511 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 74]
theorem n511 : Done ms511 := by
  apply Done.branch 0 5 [33, 97, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n492
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n496
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n501
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n501
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n510
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n510
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n510
end EFLPairProof18
