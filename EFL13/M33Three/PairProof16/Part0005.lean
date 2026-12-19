module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0003
public import EFL13.M33Three.PairProof16.Part0004
public import EFL13.M33Three.Words16.Part0002
public import EFL13.M33Three.Words16.Part0003
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms320 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090, 2177]
theorem n320 : Done ms320 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ab867543201 (by decide +kernel) n196
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n273
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n273
  · exact Done.rename 0xcba9867524301 (by decide +kernel) n273
  · exact Done.rename 0xcba9867254301 (by decide +kernel) n273
  · exact Done.rename 0xc9ab867543201 (by decide +kernel) n312
def ms321 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090, 2180, 2049]
theorem n321 : Done ms321 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok321
def ms322 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090, 2180, 2057]
theorem n322 : Done ms322 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok322
def ms323 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090, 2180]
theorem n323 : Done ms323 := by
  apply Done.branch 0 11 [2049, 2057, 2065, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n321
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n322
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n322
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n322
def ms324 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090]
theorem n324 : Done ms324 := by
  apply Done.branch 7 11 [2176, 2177, 2180, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n319
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n320
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n323
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n323
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n323
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n323
def ms325 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769]
theorem n325 : Done ms325 := by
  apply Done.branch 1 6 [66, 70, 74, 82, 98, 578, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n297
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n305
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n305
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n305
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n305
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n314
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n324
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n324
def ms326 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130]
theorem n326 : Done ms326 := by
  apply Done.branch 0 8 [257, 261, 265, 273, 289, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n200
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n278
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n278
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n278
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n278
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n325
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n325
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n325
def ms327 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 80, 160, 272, 68]
theorem n327 : Done ms327 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok327
def ms328 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 80, 160, 272, 580]
theorem n328 : Done ms328 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok328
def ms329 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 80, 160, 272]
theorem n329 : Done ms329 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n327
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n328
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n328
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n328
def ms330 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 80, 160, 784]
theorem n330 : Done ms330 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok330
def ms331 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 80, 160]
theorem n331 : Done ms331 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n329
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n330
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n330
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n330
def ms332 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 80, 672]
theorem n332 : Done ms332 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok332
def ms333 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 80]
theorem n333 : Done ms333 := by
  apply Done.branch 5 7 [160, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n331
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n332
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n332
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n332
def ms334 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 592, 1025]
theorem n334 : Done ms334 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok334
def ms335 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 592, 1029]
theorem n335 : Done ms335 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok335
def ms336 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 592, 1153]
theorem n336 : Done ms336 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok336
def ms337 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66, 592]
theorem n337 : Done ms337 := by
  apply Done.branch 0 10 [1025, 1029, 1033, 1153, 1281] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n334
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n335
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n335
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n336
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n336
def ms338 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 66]
theorem n338 : Done ms338 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n333
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n337
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n337
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n337
def ms339 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 82, 160, 288, 68]
theorem n339 : Done ms339 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok339
def ms340 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 82, 160, 288, 580]
theorem n340 : Done ms340 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok340
def ms341 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 82, 160, 288]
theorem n341 : Done ms341 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n339
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n340
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n340
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n340
def ms342 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 82, 160, 800]
theorem n342 : Done ms342 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok342
def ms343 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 82, 160]
theorem n343 : Done ms343 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n341
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n342
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n342
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n342
def ms344 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 82, 672]
theorem n344 : Done ms344 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok344
def ms345 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 82]
theorem n345 : Done ms345 := by
  apply Done.branch 5 7 [160, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n343
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n344
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n344
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n344
def ms346 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 578, 1025, 2049]
theorem n346 : Done ms346 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok346
def ms347 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 578, 1025, 2053]
theorem n347 : Done ms347 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok347
def ms348 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 578, 1025, 2177]
theorem n348 : Done ms348 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok348
def ms349 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 578, 1025]
theorem n349 : Done ms349 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n346
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n347
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n347
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n348
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n348
def ms350 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 578, 1029]
theorem n350 : Done ms350 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok350
def ms351 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 578, 1153]
theorem n351 : Done ms351 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok351
def ms352 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33, 578]
theorem n352 : Done ms352 := by
  apply Done.branch 0 10 [1025, 1029, 1033, 1153, 1281] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n349
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n350
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n350
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n351
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n351
def ms353 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 33]
theorem n353 : Done ms353 := by
  apply Done.branch 1 6 [66, 82, 98, 578, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n338
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n345
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n345
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n352
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n352
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n352
def ms354 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 161, 68, 272, 72]
theorem n354 : Done ms354 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok354
def ms355 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 161, 68, 272, 584]
theorem n355 : Done ms355 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok355
def ms356 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 161, 68, 272]
theorem n356 : Done ms356 := by
  apply Done.branch 3 6 [72, 584, 1096, 2120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n354
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n355
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n355
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n355
def ms357 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 161, 68, 784]
theorem n357 : Done ms357 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok357
def ms358 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 161, 68]
theorem n358 : Done ms358 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n356
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n357
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n357
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n357
def ms359 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 161, 580]
theorem n359 : Done ms359 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok359
def ms360 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 161]
theorem n360 : Done ms360 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n358
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n359
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n359
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n359
def ms361 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 545, 160, 80, 288]
theorem n361 : Done ms361 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok361
def ms362 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 545, 160, 80, 1312]
theorem n362 : Done ms362 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok362
def ms363 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 545, 160, 80]
theorem n363 : Done ms363 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n361
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n362
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n362
def ms364 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 545, 160, 82]
theorem n364 : Done ms364 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok364
def ms365 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 545, 160, 592]
theorem n365 : Done ms365 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok365
def ms366 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 545, 160, 1104]
theorem n366 : Done ms366 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok366
def ms367 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 545, 160]
theorem n367 : Done ms367 := by
  apply Done.branch 4 6 [80, 82, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n363
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n364
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n365
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n366
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n366
def ms368 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 545, 1184]
theorem n368 : Done ms368 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok368
def ms369 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17, 545]
theorem n369 : Done ms369 := by
  apply Done.branch 5 7 [160, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n367
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n368
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n368
def ms370 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 17]
theorem n370 : Done ms370 := by
  apply Done.branch 0 5 [33, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n353
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n360
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n360
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n369
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n369
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n369
def ms371 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 145, 96, 33, 68]
theorem n371 : Done ms371 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok371
def ms372 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 145, 96, 33, 580]
theorem n372 : Done ms372 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok372
def ms373 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 145, 96, 33]
theorem n373 : Done ms373 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n371
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n372
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n372
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n372
def ms374 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 145, 96, 289]
theorem n374 : Done ms374 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok374
def ms375 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 145, 96, 545]
theorem n375 : Done ms375 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok375
def ms376 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 145, 96]
theorem n376 : Done ms376 := by
  apply Done.branch 0 5 [33, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n373
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n374
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n375
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n375
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n375
def ms377 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 145, 98]
theorem n377 : Done ms377 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok377
def ms378 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 145, 608]
theorem n378 : Done ms378 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok378
def ms379 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 145]
theorem n379 : Done ms379 := by
  apply Done.branch 5 6 [96, 98, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n376
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n377
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n378
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n378
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n378
def ms380 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 529, 161]
theorem n380 : Done ms380 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok380
def ms381 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 529, 1057]
theorem n381 : Done ms381 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok381
def ms382 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266, 529]
theorem n382 : Done ms382 := by
  apply Done.branch 0 5 [33, 161, 289, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n369
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n380
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n380
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n381
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n381
def ms383 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 134, 266]
theorem n383 : Done ms383 := by
  apply Done.branch 0 4 [17, 145, 273, 529, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n370
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n379
  · exact Done.rename 0xcba9786542310 (by decide +kernel) n379
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n382
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n382
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n382
end EFLPairProof16
