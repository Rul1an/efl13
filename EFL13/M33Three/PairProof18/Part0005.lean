module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0004
public import EFL13.M33Three.Words18.Part0002
public import EFL13.M33Three.Words18.Part0003
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms320 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545, 160, 288, 648]
theorem n320 : Done ms320 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok320
def ms321 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545, 160, 288]
theorem n321 : Done ms321 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n319
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n320
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n320
def ms322 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545, 160, 1312]
theorem n322 : Done ms322 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok322
def ms323 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545, 160]
theorem n323 : Done ms323 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n321
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n322
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n322
def ms324 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545, 1184]
theorem n324 : Done ms324 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok324
def ms325 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545]
theorem n325 : Done ms325 := by
  apply Done.branch 5 7 [160, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n323
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n324
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n324
def ms326 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18]
theorem n326 : Done ms326 := by
  apply Done.branch 0 5 [33, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n309
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n315
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n315
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n325
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n325
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n325
def ms327 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 146, 288, 257]
theorem n327 : Done ms327 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok327
def ms328 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 146, 288, 265]
theorem n328 : Done ms328 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok328
def ms329 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 146, 288, 769]
theorem n329 : Done ms329 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok329
def ms330 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 146, 288]
theorem n330 : Done ms330 := by
  apply Done.branch 0 8 [257, 265, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n327
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n328
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n329
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n329
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n329
def ms331 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 146, 289]
theorem n331 : Done ms331 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok331
def ms332 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 146, 800]
theorem n332 : Done ms332 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok332
def ms333 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 146]
theorem n333 : Done ms333 := by
  apply Done.branch 5 8 [288, 289, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n330
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n331
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n332
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n332
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n332
def ms334 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 530, 161]
theorem n334 : Done ms334 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok334
def ms335 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 530, 545]
theorem n335 : Done ms335 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok335
def ms336 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 530, 1057]
theorem n336 : Done ms336 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok336
def ms337 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 530]
theorem n337 : Done ms337 := by
  apply Done.branch 0 5 [33, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876452301 (by decide +kernel) n325
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n334
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n334
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n335
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n336
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n336
def ms338 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74]
theorem n338 : Done ms338 := by
  apply Done.branch 1 4 [18, 146, 274, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n326
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n333
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n333
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n337
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n337
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n337
def ms339 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1280, 2304, 96, 144]
theorem n339 : Done ms339 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok339
def ms340 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1280, 2304, 96, 656]
theorem n340 : Done ms340 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok340
def ms341 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1280, 2304, 96]
theorem n341 : Done ms341 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n339
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n340
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n340
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n340
def ms342 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1280, 2304, 608]
theorem n342 : Done ms342 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok342
def ms343 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1280, 2304]
theorem n343 : Done ms343 := by
  apply Done.branch 5 6 [96, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n341
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n342
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n342
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n342
def ms344 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1280, 2305]
theorem n344 : Done ms344 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok344
def ms345 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1280, 2308]
theorem n345 : Done ms345 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok345
def ms346 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1280, 2320]
theorem n346 : Done ms346 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok346
def ms347 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1280]
theorem n347 : Done ms347 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n343
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n344
  · exact Done.rename 0xcba9867452301 (by decide +kernel) n344
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n345
  · exact Done.rename 0xcba9867452301 (by decide +kernel) n345
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n346
  · exact Done.rename 0xcba9867452301 (by decide +kernel) n346
def ms348 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1281]
theorem n348 : Done ms348 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok348
def ms349 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1284, 288]
theorem n349 : Done ms349 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok349
def ms350 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1284, 289]
theorem n350 : Done ms350 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok350
def ms351 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1284, 2336]
theorem n351 : Done ms351 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok351
def ms352 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1284]
theorem n352 : Done ms352 := by
  apply Done.branch 5 8 [288, 289, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n349
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n350
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n351
def ms353 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1296, 288]
theorem n353 : Done ms353 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok353
def ms354 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1296, 289]
theorem n354 : Done ms354 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok354
def ms355 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1296, 2336]
theorem n355 : Done ms355 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok355
def ms356 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768, 1296]
theorem n356 : Done ms356 := by
  apply Done.branch 5 8 [288, 289, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n353
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n354
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n355
def ms357 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 768]
theorem n357 : Done ms357 := by
  apply Done.branch 8 10 [1280, 1281, 1282, 1284, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n347
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n348
  · exact Done.rename 0xcba9867452301 (by decide +kernel) n348
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n352
  · exact Done.rename 0xcba9867452301 (by decide +kernel) n352
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n356
  · exact Done.rename 0xcba9867452301 (by decide +kernel) n356
def ms358 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 769, 288, 272, 9]
theorem n358 : Done ms358 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok358
def ms359 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 769, 288, 272, 1033]
theorem n359 : Done ms359 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok359
def ms360 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 769, 288, 272]
theorem n360 : Done ms360 := by
  apply Done.branch 0 3 [9, 1033, 2057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n358
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n359
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n359
def ms361 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 769, 288, 274]
theorem n361 : Done ms361 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok361
def ms362 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 769, 288, 1296]
theorem n362 : Done ms362 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok362
def ms363 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 769, 288]
theorem n363 : Done ms363 := by
  apply Done.branch 4 8 [272, 274, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n360
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n361
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n362
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n362
def ms364 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 769, 1312]
theorem n364 : Done ms364 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok364
def ms365 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 769]
theorem n365 : Done ms365 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n363
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n364
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n364
def ms366 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 772, 288, 258, 272]
theorem n366 : Done ms366 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok366
def ms367 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 772, 288, 258, 1296]
theorem n367 : Done ms367 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok367
def ms368 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 772, 288, 258]
theorem n368 : Done ms368 := by
  apply Done.branch 4 8 [272, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n366
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n367
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n367
def ms369 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 772, 288, 274]
theorem n369 : Done ms369 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok369
def ms370 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 772, 288, 1282]
theorem n370 : Done ms370 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok370
def ms371 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 772, 288]
theorem n371 : Done ms371 := by
  apply Done.branch 1 8 [258, 274, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n368
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n369
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n370
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n370
def ms372 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 772, 289]
theorem n372 : Done ms372 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok372
def ms373 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 772, 1312]
theorem n373 : Done ms373 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok373
def ms374 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 772]
theorem n374 : Done ms374 := by
  apply Done.branch 5 8 [288, 289, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n371
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n372
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n373
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n373
def ms375 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 784, 288, 144, 257]
theorem n375 : Done ms375 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok375
def ms376 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 784, 288, 144, 265]
theorem n376 : Done ms376 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok376
def ms377 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 784, 288, 144, 1281]
theorem n377 : Done ms377 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok377
def ms378 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 784, 288, 144]
theorem n378 : Done ms378 := by
  apply Done.branch 0 8 [257, 265, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n375
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n376
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n377
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n377
def ms379 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 784, 288, 1168]
theorem n379 : Done ms379 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok379
def ms380 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 784, 288]
theorem n380 : Done ms380 := by
  apply Done.branch 4 7 [144, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n378
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n379
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n379
def ms381 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 784, 289]
theorem n381 : Done ms381 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok381
def ms382 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 784, 1312]
theorem n382 : Done ms382 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok382
def ms383 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 138, 784]
theorem n383 : Done ms383 := by
  apply Done.branch 5 8 [288, 289, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n380
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n381
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n382
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n382
end EFLPairProof18
