module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0005
public import EFL13.M33Three.WordsVijfVrij.Part0003
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms384 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2120, 4104, 2064]
theorem n384 : Done ms384 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok384
def ms385 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2120, 4104, 2096]
theorem n385 : Done ms385 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok385
def ms386 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2120, 4104, 2192]
theorem n386 : Done ms386 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok386
def ms387 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2120, 4104]
theorem n387 : Done ms387 := by
  apply Done.branch 4 11 [2064, 2096, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n384
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n385
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n386
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n386
def ms388 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2120, 4232]
theorem n388 : Done ms388 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok388
def ms389 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2120]
theorem n389 : Done ms389 := by
  apply Done.branch 3 12 [4104, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n387
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n388
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n388
def ms390 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032]
theorem n390 : Done ms390 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n383
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n389
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n389
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n389
def ms391 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1096, 2184]
theorem n391 : Done ms391 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok391
def ms392 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1096]
theorem n392 : Done ms392 := by
  apply Done.branch 3 11 [2056, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcab9876543120 (by decide +kernel) n389
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n391
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n391
def ms393 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528]
theorem n393 : Done ms393 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n390
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n392
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n392
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n392
def ms394 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 592, 129]
theorem n394 : Done ms394 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok394
def ms395 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 592, 1153]
theorem n395 : Done ms395 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok395
def ms396 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 592]
theorem n396 : Done ms396 := by
  apply Done.branch 0 7 [129, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n394
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n395
  · exact Done.rename 0xcab9876543120 (by decide +kernel) n395
def ms397 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552]
theorem n397 : Done ms397 := by
  apply Done.branch 4 9 [528, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n393
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n396
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n396
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n396
def ms398 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052]
theorem n398 : Done ms398 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n373
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n397
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n397
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n397
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n397
def ms399 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1028, 2050, 4100, 552]
theorem n399 : Done ms399 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok399
def ms400 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1028, 2050, 4100, 584]
theorem n400 : Done ms400 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok400
def ms401 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1028, 2050, 4100]
theorem n401 : Done ms401 := by
  apply Done.branch 3 9 [520, 552, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876523140 (by decide +kernel) n358
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n399
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n400
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n400
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n400
def ms402 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1028, 2050, 4164]
theorem n402 : Done ms402 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok402
def ms403 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1028, 2050]
theorem n403 : Done ms403 := by
  apply Done.branch 2 12 [4100, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n401
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n402
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n402
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n402
def ms404 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1028, 2114]
theorem n404 : Done ms404 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok404
def ms405 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1028]
theorem n405 : Done ms405 := by
  apply Done.branch 1 11 [2050, 2114, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n403
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n404
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n404
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n404
def ms406 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1092, 640]
theorem n406 : Done ms406 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok406
def ms407 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1092, 642]
theorem n407 : Done ms407 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok407
def ms408 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1092, 648]
theorem n408 : Done ms408 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok408
def ms409 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064, 1092]
theorem n409 : Done ms409 := by
  apply Done.branch 7 9 [640, 642, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n406
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n407
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n408
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n408
def ms410 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2064]
theorem n410 : Done ms410 := by
  apply Done.branch 2 10 [1028, 1092, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n405
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n409
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n409
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n409
def ms411 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2128, 2050, 1040]
theorem n411 : Done ms411 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok411
def ms412 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2128, 2050, 1072]
theorem n412 : Done ms412 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok412
def ms413 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2128, 2050, 1168]
theorem n413 : Done ms413 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok413
def ms414 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2128, 2050]
theorem n414 : Done ms414 := by
  apply Done.branch 4 10 [1040, 1072, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n411
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n412
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n413
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n413
def ms415 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2128, 2178]
theorem n415 : Done ms415 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok415
def ms416 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516, 2128]
theorem n416 : Done ms416 := by
  apply Done.branch 1 11 [2050, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n414
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n415
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n415
def ms417 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 516]
theorem n417 : Done ms417 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n410
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n416
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n416
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n416
def ms418 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 580, 1028, 4100, 560]
theorem n418 : Done ms418 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok418
def ms419 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 580, 1028, 4100, 656]
theorem n419 : Done ms419 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok419
def ms420 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 580, 1028, 4100]
theorem n420 : Done ms420 := by
  apply Done.branch 4 9 [528, 560, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9875642310 (by decide +kernel) n387
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n418
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n419
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n419
def ms421 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 580, 1028, 4228]
theorem n421 : Done ms421 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok421
def ms422 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 580, 1028]
theorem n422 : Done ms422 := by
  apply Done.branch 2 12 [4100, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n420
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n421
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n421
def ms423 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 580, 1156, 65]
theorem n423 : Done ms423 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok423
def ms424 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 580, 1156, 1089]
theorem n424 : Done ms424 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok424
def ms425 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 580, 1156]
theorem n425 : Done ms425 := by
  apply Done.branch 0 6 [65, 1089, 2113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n423
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n424
  · exact Done.rename 0xcab9856741230 (by decide +kernel) n424
def ms426 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056, 580]
theorem n426 : Done ms426 := by
  apply Done.branch 2 10 [1028, 1156, 1284] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n422
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n425
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n425
def ms427 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2056]
theorem n427 : Done ms427 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n417
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n426
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n426
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n426
def ms428 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2120, 528, 1040]
theorem n428 : Done ms428 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok428
def ms429 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2120, 528, 1072]
theorem n429 : Done ms429 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok429
def ms430 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2120, 528, 1168]
theorem n430 : Done ms430 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok430
def ms431 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2120, 528]
theorem n431 : Done ms431 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n428
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n429
  · exact Done.rename 0xcba9875642310 (by decide +kernel) n429
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n430
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n430
def ms432 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2120, 560]
theorem n432 : Done ms432 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok432
def ms433 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2120, 656]
theorem n433 : Done ms433 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok433
def ms434 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084, 2120]
theorem n434 : Done ms434 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n431
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n432
  · exact Done.rename 0xcba9875642310 (by decide +kernel) n432
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n433
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n433
def ms435 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2084]
theorem n435 : Done ms435 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n427
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n434
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n434
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n434
def ms436 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026]
theorem n436 : Done ms436 := by
  apply Done.branch 2 11 [2052, 2084, 2116, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n398
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n435
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n435
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n435
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n435
def ms437 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1040, 544, 516, 520]
theorem n437 : Done ms437 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok437
def ms438 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1040, 544, 516, 584]
theorem n438 : Done ms438 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok438
def ms439 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1040, 544, 516]
theorem n439 : Done ms439 := by
  apply Done.branch 3 9 [520, 584, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n437
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n438
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n438
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n438
def ms440 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1040, 544, 580]
theorem n440 : Done ms440 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok440
def ms441 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1040, 544]
theorem n441 : Done ms441 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n439
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n440
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n440
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n440
def ms442 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1040, 548]
theorem n442 : Done ms442 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok442
def ms443 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1040]
theorem n443 : Done ms443 := by
  apply Done.branch 5 9 [544, 548, 552, 560] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n441
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n442
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n442
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n442
def ms444 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1104, 576, 2064]
theorem n444 : Done ms444 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok444
def ms445 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1104, 576, 2096]
theorem n445 : Done ms445 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok445
def ms446 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1104, 576, 2192]
theorem n446 : Done ms446 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok446
def ms447 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1058, 1028, 2050, 1032, 514, 1104, 576]
theorem n447 : Done ms447 := by
  apply Done.branch 4 11 [2064, 2096, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n444
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n445
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n446
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n446
end EFLPairProofVijfVrij
