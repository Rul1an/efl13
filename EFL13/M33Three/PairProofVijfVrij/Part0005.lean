module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0002
public import EFL13.M33Three.PairProofVijfVrij.Part0003
public import EFL13.M33Three.PairProofVijfVrij.Part0004
public import EFL13.M33Three.WordsVijfVrij.Part0002
public import EFL13.M33Three.WordsVijfVrij.Part0003
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms320 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058]
theorem n320 : Done ms320 := by
  apply Done.branch 5 11 [2080, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n308
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n319
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n319
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n319
def ms321 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576]
theorem n321 : Done ms321 := by
  apply Done.branch 5 10 [1056, 1058, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n245
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n320
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n320
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n320
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n320
def ms322 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 768, 1088, 68, 72, 130]
theorem n322 : Done ms322 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok322
def ms323 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 768, 1088, 68, 72, 2178]
theorem n323 : Done ms323 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok323
def ms324 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 768, 1088, 68, 72]
theorem n324 : Done ms324 := by
  apply Done.branch 1 7 [130, 2178, 4226] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n322
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n323
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n323
def ms325 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 768, 1088, 68, 2120]
theorem n325 : Done ms325 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok325
def ms326 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 768, 1088, 68]
theorem n326 : Done ms326 := by
  apply Done.branch 3 6 [72, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n324
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n325
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n325
def ms327 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 768, 1088, 2116]
theorem n327 : Done ms327 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok327
def ms328 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 768, 1088]
theorem n328 : Done ms328 := by
  apply Done.branch 2 6 [68, 2116, 4164] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n326
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n327
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n327
def ms329 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 768, 1092]
theorem n329 : Done ms329 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok329
def ms330 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 768]
theorem n330 : Done ms330 := by
  apply Done.branch 6 10 [1088, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n328
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n329
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n329
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n329
def ms331 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 772, 2080]
theorem n331 : Done ms331 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok331
def ms332 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 772, 2082]
theorem n332 : Done ms332 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok332
def ms333 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 772, 2088]
theorem n333 : Done ms333 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok333
def ms334 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153, 772]
theorem n334 : Done ms334 := by
  apply Done.branch 5 11 [2080, 2082, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n331
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n332
  · exact Done.rename 0xcba9678543120 (by decide +kernel) n332
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n333
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n333
def ms335 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1153]
theorem n335 : Done ms335 := by
  apply Done.branch 8 9 [768, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n330
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n334
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n334
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n334
def ms336 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1156, 2305]
theorem n336 : Done ms336 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok336
def ms337 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1156, 2308]
theorem n337 : Done ms337 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok337
def ms338 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1156, 2312]
theorem n338 : Done ms338 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok338
def ms339 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578, 1156]
theorem n339 : Done ms339 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xc9ba587643210 (by decide +kernel) n146
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n336
  · exact Done.rename 0xcba9875643201 (by decide +kernel) n336
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n337
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n338
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n338
def ms340 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 578]
theorem n340 : Done ms340 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a857643210 (by decide +kernel) n147
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n335
  · exact Done.rename 0xcba9875643201 (by decide +kernel) n335
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n339
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n339
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n339
def ms341 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545]
theorem n341 : Done ms341 := by
  apply Done.branch 6 9 [576, 578, 580, 584, 592] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n321
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n340
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n340
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n340
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n340
def ms342 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608]
theorem n342 : Done ms342 := by
  apply Done.branch 5 9 [544, 545, 546, 548, 552, 560] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n149
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n341
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n341
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n341
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n341
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n341
def ms343 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4100, 528, 1032, 2049]
theorem n343 : Done ms343 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok343
def ms344 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4100, 528, 1032, 2081]
theorem n344 : Done ms344 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok344
def ms345 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4100, 528, 1032]
theorem n345 : Done ms345 := by
  apply Done.branch 0 11 [2049, 2081, 2113, 2177, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n343
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n344
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n344
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n344
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n344
def ms346 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4100, 528, 1064]
theorem n346 : Done ms346 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok346
def ms347 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4100, 528]
theorem n347 : Done ms347 := by
  apply Done.branch 3 10 [1032, 1064, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n345
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n346
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n346
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n346
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n346
def ms348 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4100, 560, 2064]
theorem n348 : Done ms348 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok348
def ms349 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4100, 560, 2128]
theorem n349 : Done ms349 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok349
def ms350 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4100, 560]
theorem n350 : Done ms350 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n348
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n349
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n349
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n349
def ms351 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4100]
theorem n351 : Done ms351 := by
  apply Done.branch 4 9 [528, 560, 592, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n347
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n350
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n350
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n350
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n350
def ms352 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4132, 4104, 516]
theorem n352 : Done ms352 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok352
def ms353 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4132, 4104, 580]
theorem n353 : Done ms353 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok353
def ms354 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4132, 4104]
theorem n354 : Done ms354 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n352
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n353
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n353
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n353
def ms355 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4132, 4168]
theorem n355 : Done ms355 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok355
def ms356 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050, 4132]
theorem n356 : Done ms356 := by
  apply Done.branch 3 12 [4104, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n354
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n355
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n355
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n355
def ms357 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2050]
theorem n357 : Done ms357 := by
  apply Done.branch 2 12 [4100, 4132, 4164, 4228, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n351
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n356
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n356
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n356
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n356
def ms358 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2082, 2056, 4098, 2064, 514]
theorem n358 : Done ms358 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok358
def ms359 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2082, 2056, 4098, 2064, 578]
theorem n359 : Done ms359 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok359
def ms360 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2082, 2056, 4098, 2064]
theorem n360 : Done ms360 := by
  apply Done.branch 1 9 [514, 578, 642, 770] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n358
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n359
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n359
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n359
def ms361 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2082, 2056, 4098, 2128]
theorem n361 : Done ms361 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok361
def ms362 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2082, 2056, 4098]
theorem n362 : Done ms362 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n360
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n361
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n361
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n361
def ms363 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2082, 2056, 4162]
theorem n363 : Done ms363 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok363
def ms364 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2082, 2056]
theorem n364 : Done ms364 := by
  apply Done.branch 1 12 [4098, 4162, 4226, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n362
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n363
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n363
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n363
def ms365 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2082, 2120]
theorem n365 : Done ms365 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok365
def ms366 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040, 2082]
theorem n366 : Done ms366 := by
  apply Done.branch 3 11 [2056, 2120, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n364
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n365
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n365
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n365
def ms367 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1040]
theorem n367 : Done ms367 := by
  apply Done.branch 1 11 [2050, 2082, 2114, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n357
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n366
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n366
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n366
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n366
def ms368 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1072, 2128, 4104]
theorem n368 : Done ms368 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok368
def ms369 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1072, 2128, 4136]
theorem n369 : Done ms369 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok369
def ms370 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1072, 2128, 4232]
theorem n370 : Done ms370 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok370
def ms371 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1072, 2128]
theorem n371 : Done ms371 := by
  apply Done.branch 3 12 [4104, 4136, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n368
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n369
  · exact Done.rename 0xcab9875643120 (by decide +kernel) n369
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n370
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n370
def ms372 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520, 1072]
theorem n372 : Done ms372 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9876513420 (by decide +kernel) n366
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n371
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n371
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n371
def ms373 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 520]
theorem n373 : Done ms373 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n367
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n372
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n372
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n372
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n372
def ms374 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056, 514, 4104, 516, 1040]
theorem n374 : Done ms374 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok374
def ms375 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056, 514, 4104, 516, 1072]
theorem n375 : Done ms375 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok375
def ms376 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056, 514, 4104, 516, 1104]
theorem n376 : Done ms376 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok376
def ms377 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056, 514, 4104, 516]
theorem n377 : Done ms377 := by
  apply Done.branch 4 10 [1040, 1072, 1104, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n374
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n375
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n376
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n376
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n376
def ms378 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056, 514, 4104, 580]
theorem n378 : Done ms378 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok378
def ms379 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056, 514, 4104]
theorem n379 : Done ms379 := by
  apply Done.branch 2 9 [516, 580, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n377
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n378
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n378
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n378
def ms380 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056, 514, 4168]
theorem n380 : Done ms380 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok380
def ms381 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056, 514]
theorem n381 : Done ms381 := by
  apply Done.branch 3 12 [4104, 4168, 4232, 4360] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n379
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n380
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n380
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n380
def ms382 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056, 578]
theorem n382 : Done ms382 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok382
def ms383 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4609, 1026, 2052, 552, 528, 1032, 2056]
theorem n383 : Done ms383 := by
  apply Done.branch 1 9 [514, 578, 642, 770] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n381
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n382
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n382
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n382
end EFLPairProofVijfVrij
