module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0003
public import EFL13.M33Three.PairProof16.Part0004
public import EFL13.M33Three.PairProof16.Part0005
public import EFL13.M33Three.Words16.Part0003
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms384 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 74, 257, 272, 288]
theorem n384 : Done ms384 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok384
def ms385 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 74, 257, 272, 1312]
theorem n385 : Done ms385 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok385
def ms386 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 74, 257, 272]
theorem n386 : Done ms386 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n384
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n385
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n385
def ms387 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 74, 257, 1296]
theorem n387 : Done ms387 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok387
def ms388 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 74, 257]
theorem n388 : Done ms388 := by
  apply Done.branch 4 8 [272, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n386
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n387
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n387
def ms389 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 74, 261]
theorem n389 : Done ms389 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok389
def ms390 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 74, 273]
theorem n390 : Done ms390 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok390
def ms391 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 74, 1281]
theorem n391 : Done ms391 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok391
def ms392 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 74]
theorem n392 : Done ms392 := by
  apply Done.branch 0 8 [257, 261, 265, 273, 289, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n388
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n389
  · exact Done.rename 0xcba9867542310 (by decide +kernel) n389
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n390
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n390
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n391
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n391
def ms393 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 1090, 2176, 2049, 640]
theorem n393 : Done ms393 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok393
def ms394 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 1090, 2176, 2049, 648]
theorem n394 : Done ms394 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok394
def ms395 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 1090, 2176, 2049]
theorem n395 : Done ms395 := by
  apply Done.branch 7 9 [640, 648, 656, 672] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n393
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n394
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n394
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n394
def ms396 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 1090, 2176, 2053]
theorem n396 : Done ms396 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok396
def ms397 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 1090, 2176, 2057]
theorem n397 : Done ms397 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok397
def ms398 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 1090, 2176, 2305]
theorem n398 : Done ms398 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok398
def ms399 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 1090, 2176]
theorem n399 : Done ms399 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n395
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n396
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n397
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n397
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n397
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n398
def ms400 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 1090, 2184]
theorem n400 : Done ms400 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok400
def ms401 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129, 1090]
theorem n401 : Done ms401 := by
  apply Done.branch 7 11 [2176, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n399
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n400
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n400
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n400
def ms402 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 129]
theorem n402 : Done ms402 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n288
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n392
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n392
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n392
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n401
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n401
def ms403 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 66, 261]
theorem n403 : Done ms403 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok403
def ms404 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 66, 273]
theorem n404 : Done ms404 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok404
def ms405 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 66, 1281]
theorem n405 : Done ms405 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok405
def ms406 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 66]
theorem n406 : Done ms406 := by
  apply Done.branch 0 8 [257, 261, 273, 289, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n218
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n403
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n404
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n404
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n405
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n405
def ms407 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 74, 257]
theorem n407 : Done ms407 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok407
def ms408 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 74, 261]
theorem n408 : Done ms408 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok408
def ms409 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 74, 273]
theorem n409 : Done ms409 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok409
def ms410 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 74, 1281]
theorem n410 : Done ms410 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok410
def ms411 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 74]
theorem n411 : Done ms411 := by
  apply Done.branch 0 8 [257, 261, 273, 289, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n407
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n408
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n409
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n409
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n410
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n410
def ms412 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 82]
theorem n412 : Done ms412 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok412
def ms413 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137, 1090]
theorem n413 : Done ms413 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok413
def ms414 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 137]
theorem n414 : Done ms414 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n406
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n411
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n412
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n412
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n413
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n413
def ms415 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641, 66, 261]
theorem n415 : Done ms415 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok415
def ms416 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641, 66, 265]
theorem n416 : Done ms416 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok416
def ms417 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641, 66, 1281]
theorem n417 : Done ms417 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok417
def ms418 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641, 66]
theorem n418 : Done ms418 := by
  apply Done.branch 0 8 [257, 261, 265, 273, 289, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n267
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n415
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n416
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n416
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n416
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n417
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n417
def ms419 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641, 74, 17]
theorem n419 : Done ms419 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok419
def ms420 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641, 74, 273]
theorem n420 : Done ms420 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok420
def ms421 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641, 74, 1041]
theorem n421 : Done ms421 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok421
def ms422 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641, 74]
theorem n422 : Done ms422 := by
  apply Done.branch 0 4 [17, 273, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n419
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n420
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n421
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n421
def ms423 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641, 1090]
theorem n423 : Done ms423 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok423
def ms424 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 641]
theorem n424 : Done ms424 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n418
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n422
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n422
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n422
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n423
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n423
def ms425 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 1153, 2050, 2176, 66]
theorem n425 : Done ms425 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok425
def ms426 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 1153, 2050, 2176, 74]
theorem n426 : Done ms426 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok426
def ms427 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 1153, 2050, 2176, 1090]
theorem n427 : Done ms427 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok427
def ms428 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 1153, 2050, 2176]
theorem n428 : Done ms428 := by
  apply Done.branch 1 6 [66, 74, 82, 98, 1090] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n425
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n426
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n426
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n426
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n427
def ms429 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 1153, 2050, 2184]
theorem n429 : Done ms429 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok429
def ms430 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 1153, 2050]
theorem n430 : Done ms430 := by
  apply Done.branch 7 11 [2176, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n428
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n429
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n429
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n429
def ms431 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 1153, 2058]
theorem n431 : Done ms431 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok431
def ms432 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 1153, 2114]
theorem n432 : Done ms432 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok432
def ms433 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770, 1153]
theorem n433 : Done ms433 := by
  apply Done.branch 1 11 [2050, 2058, 2066, 2082, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n430
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n431
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n431
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n431
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n432
def ms434 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 770]
theorem n434 : Done ms434 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n402
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n414
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n414
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n414
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n424
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n433
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n433
def ms435 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134]
theorem n435 : Done ms435 := by
  apply Done.branch 1 8 [258, 266, 274, 290, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n278
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n383
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n383
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n383
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n434
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n434
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n434
def ms436 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2304, 513, 1280, 2112]
theorem n436 : Done ms436 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok436
def ms437 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2304, 513, 1280, 2116]
theorem n437 : Done ms437 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok437
def ms438 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2304, 513, 1280]
theorem n438 : Done ms438 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n436
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n437
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n437
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n437
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n437
def ms439 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2304, 513, 1284]
theorem n439 : Done ms439 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok439
def ms440 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2304, 513]
theorem n440 : Done ms440 := by
  apply Done.branch 8 10 [1280, 1284, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n438
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n439
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n439
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n439
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n439
def ms441 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2304, 517]
theorem n441 : Done ms441 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok441
def ms442 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2304]
theorem n442 : Done ms442 := by
  apply Done.branch 0 9 [513, 517, 521, 529, 545] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n440
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n441
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n441
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n441
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n441
def ms443 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2308, 768]
theorem n443 : Done ms443 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok443
def ms444 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2308, 776]
theorem n444 : Done ms444 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok444
def ms445 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088, 2308]
theorem n445 : Done ms445 := by
  apply Done.branch 8 9 [768, 776, 784, 800] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n443
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n444
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n444
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n444
def ms446 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1088]
theorem n446 : Done ms446 := by
  apply Done.branch 8 11 [2304, 2308, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n442
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n445
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n445
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n445
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n445
def ms447 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 642, 257, 1026, 2050, 129, 1092, 1280, 2112]
theorem n447 : Done ms447 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok447
end EFLPairProof16
