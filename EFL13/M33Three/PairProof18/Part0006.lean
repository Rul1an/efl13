module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0004
public import EFL13.M33Three.PairProof18.Part0005
public import EFL13.M33Three.Words18.Part0003
public import EFL13.M33Three.Words18.Part0004
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms384 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138]
theorem n384 : Done ms384 := by
  apply Done.branch 8 9 [768, 769, 770, 772, 776, 784, 800] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n357
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n365
  · exact Done.rename 0xcba9867452301 (by decide +kernel) n365
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n374
  · exact Done.rename 0xcba9867452301 (by decide +kernel) n374
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n383
  · exact Done.rename 0xcba9867452301 (by decide +kernel) n383
def ms385 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2304, 1280, 2176]
theorem n385 : Done ms385 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok385
def ms386 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2304, 1280, 2177]
theorem n386 : Done ms386 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok386
def ms387 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2304, 1280, 2180]
theorem n387 : Done ms387 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok387
def ms388 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2304, 1280, 2192]
theorem n388 : Done ms388 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok388
def ms389 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2304, 1280]
theorem n389 : Done ms389 := by
  apply Done.branch 7 11 [2176, 2177, 2178, 2180, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n385
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n386
  · exact Done.rename 0xc786ab9452301 (by decide +kernel) n386
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n387
  · exact Done.rename 0xc786ab9452301 (by decide +kernel) n387
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n388
  · exact Done.rename 0xc786ab9452301 (by decide +kernel) n388
def ms390 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2304, 1281]
theorem n390 : Done ms390 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok390
def ms391 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2304, 1284]
theorem n391 : Done ms391 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok391
def ms392 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2304, 1296]
theorem n392 : Done ms392 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok392
def ms393 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2304]
theorem n393 : Done ms393 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n389
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n390
  · exact Done.rename 0xc786ab9452301 (by decide +kernel) n390
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n391
  · exact Done.rename 0xc786ab9452301 (by decide +kernel) n391
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n392
  · exact Done.rename 0xc786ab9452301 (by decide +kernel) n392
def ms394 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2305]
theorem n394 : Done ms394 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok394
def ms395 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2308, 258]
theorem n395 : Done ms395 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok395
def ms396 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2308, 274]
theorem n396 : Done ms396 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok396
def ms397 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2308, 1282]
theorem n397 : Done ms397 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok397
def ms398 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2308]
theorem n398 : Done ms398 := by
  apply Done.branch 1 8 [258, 274, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n395
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n396
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n397
def ms399 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152, 2320]
theorem n399 : Done ms399 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok399
def ms400 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1152]
theorem n400 : Done ms400 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n393
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n394
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n394
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n398
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n398
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n399
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n399
def ms401 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1153, 136, 258]
theorem n401 : Done ms401 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok401
def ms402 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1153, 136, 262]
theorem n402 : Done ms402 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok402
def ms403 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1153, 136, 274]
theorem n403 : Done ms403 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok403
def ms404 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1153, 136, 1282]
theorem n404 : Done ms404 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok404
def ms405 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1153, 136, 2306]
theorem n405 : Done ms405 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok405
def ms406 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1153, 136]
theorem n406 : Done ms406 := by
  apply Done.branch 1 8 [258, 262, 274, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n401
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n402
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n403
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n404
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n405
def ms407 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1153, 2184]
theorem n407 : Done ms407 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok407
def ms408 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1153]
theorem n408 : Done ms408 := by
  apply Done.branch 3 7 [136, 2184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n406
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n407
def ms409 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049, 130, 516, 1040]
theorem n409 : Done ms409 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok409
def ms410 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049, 130, 516, 1042]
theorem n410 : Done ms410 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok410
def ms411 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049, 130, 516, 1104]
theorem n411 : Done ms411 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok411
def ms412 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049, 130, 516, 1296]
theorem n412 : Done ms412 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok412
def ms413 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049, 130, 516]
theorem n413 : Done ms413 := by
  apply Done.branch 4 10 [1040, 1042, 1104, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n409
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n410
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n411
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n412
def ms414 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049, 130, 772]
theorem n414 : Done ms414 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok414
def ms415 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049, 130]
theorem n415 : Done ms415 := by
  apply Done.branch 2 9 [516, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n413
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n414
def ms416 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049, 146]
theorem n416 : Done ms416 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok416
def ms417 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049, 2178]
theorem n417 : Done ms417 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok417
def ms418 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2049]
theorem n418 : Done ms418 := by
  apply Done.branch 1 7 [130, 146, 2178] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n415
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n416
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n417
def ms419 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2057]
theorem n419 : Done ms419 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok419
def ms420 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2081]
theorem n420 : Done ms420 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok420
def ms421 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2177]
theorem n421 : Done ms421 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok421
def ms422 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156, 2305]
theorem n422 : Done ms422 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok422
def ms423 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1156]
theorem n423 : Done ms423 := by
  apply Done.branch 0 11 [2049, 2057, 2081, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n418
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n419
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n420
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n421
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n422
def ms424 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168, 2049, 2052]
theorem n424 : Done ms424 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok424
def ms425 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168, 2049, 2054]
theorem n425 : Done ms425 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok425
def ms426 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168, 2049, 2180]
theorem n426 : Done ms426 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok426
def ms427 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168, 2049, 2308]
theorem n427 : Done ms427 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok427
def ms428 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168, 2049]
theorem n428 : Done ms428 := by
  apply Done.branch 2 11 [2052, 2054, 2180, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n424
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n425
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n426
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n427
def ms429 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168, 2057]
theorem n429 : Done ms429 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok429
def ms430 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168, 2081]
theorem n430 : Done ms430 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok430
def ms431 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168, 2177]
theorem n431 : Done ms431 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok431
def ms432 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168, 2305]
theorem n432 : Done ms432 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok432
def ms433 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522, 1168]
theorem n433 : Done ms433 := by
  apply Done.branch 0 11 [2049, 2057, 2081, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n428
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n429
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n430
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n431
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n432
def ms434 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 522]
theorem n434 : Done ms434 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1156, 1160, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n400
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n408
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n408
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n423
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n423
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n433
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n433
def ms435 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69]
theorem n435 : Done ms435 := by
  apply Done.branch 1 3 [10, 74, 138, 266, 522, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876452301 (by decide +kernel) n288
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n338
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n384
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n384
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n434
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n434
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n434
def ms436 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3]
theorem n436 : Done ms436 := by
  apply Done.branch 0 2 [5, 69, 133, 261, 517, 1029, 2053] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n289
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n435
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n435
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n435
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n435
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n435
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n435
def ms437 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 130, 260, 72, 144, 288]
theorem n437 : Done ms437 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok437
def ms438 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 130, 260, 72, 144, 800]
theorem n438 : Done ms438 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok438
def ms439 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 130, 260, 72, 144]
theorem n439 : Done ms439 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n437
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n438
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n438
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n438
def ms440 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 130, 260, 72, 656]
theorem n440 : Done ms440 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok440
def ms441 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 130, 260, 72]
theorem n441 : Done ms441 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n439
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n440
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n440
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n440
def ms442 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 130, 260, 584]
theorem n442 : Done ms442 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok442
def ms443 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 130, 260]
theorem n443 : Done ms443 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n441
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n442
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n442
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n442
def ms444 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 130, 772]
theorem n444 : Done ms444 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok444
def ms445 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 130]
theorem n445 : Done ms445 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n443
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n444
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n444
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n444
def ms446 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 642, 132]
theorem n446 : Done ms446 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok446
def ms447 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 7, 9, 10, 18, 33, 65, 642, 1156]
theorem n447 : Done ms447 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok447
end EFLPairProof18
