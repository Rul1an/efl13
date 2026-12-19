module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0003
public import EFL13.M33Three.WordsVijfVrij.Part0002
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms256 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 656]
theorem n256 : Done ms256 := by
  apply Done.branch 0 6 [65, 1089, 2113, 4161] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n253
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n254
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n255
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n255
def ms257 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098]
theorem n257 : Done ms257 := by
  apply Done.branch 4 9 [528, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n252
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n256
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n256
def ms258 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4226, 1280]
theorem n258 : Done ms258 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok258
def ms259 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4226, 1281]
theorem n259 : Done ms259 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok259
def ms260 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4226, 1284]
theorem n260 : Done ms260 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok260
def ms261 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4226, 1296]
theorem n261 : Done ms261 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok261
def ms262 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4226]
theorem n262 : Done ms262 := by
  apply Done.branch 8 10 [1280, 1281, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n258
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n259
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n260
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n260
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n261
def ms263 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520]
theorem n263 : Done ms263 := by
  apply Done.branch 1 12 [4098, 4226, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n257
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n262
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n262
def ms264 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 130, 4098, 65]
theorem n264 : Done ms264 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok264
def ms265 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 130, 4098, 1089]
theorem n265 : Done ms265 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok265
def ms266 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 130, 4098, 2113]
theorem n266 : Done ms266 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok266
def ms267 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 130, 4098]
theorem n267 : Done ms267 := by
  apply Done.branch 0 6 [65, 1089, 2113, 4161] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n264
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n265
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n266
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n266
def ms268 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 130, 4354]
theorem n268 : Done ms268 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok268
def ms269 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 130]
theorem n269 : Done ms269 := by
  apply Done.branch 1 12 [4098, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n267
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n268
def ms270 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648, 4226]
theorem n270 : Done ms270 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok270
def ms271 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 648]
theorem n271 : Done ms271 := by
  apply Done.branch 1 7 [130, 4226] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n269
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n270
def ms272 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050]
theorem n272 : Done ms272 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n263
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n271
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n271
def ms273 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2178, 640, 520]
theorem n273 : Done ms273 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok273
def ms274 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2178, 640, 776]
theorem n274 : Done ms274 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok274
def ms275 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2178, 640]
theorem n275 : Done ms275 := by
  apply Done.branch 3 9 [520, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n273
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n274
def ms276 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2178, 648]
theorem n276 : Done ms276 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok276
def ms277 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2178]
theorem n277 : Done ms277 := by
  apply Done.branch 7 9 [640, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n275
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n276
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n276
def ms278 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516]
theorem n278 : Done ms278 := by
  apply Done.branch 1 11 [2050, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n272
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n277
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n277
def ms279 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 644, 130, 257]
theorem n279 : Done ms279 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok279
def ms280 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 644, 130, 1281]
theorem n280 : Done ms280 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok280
def ms281 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 644, 130, 2305]
theorem n281 : Done ms281 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok281
def ms282 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 644, 130]
theorem n282 : Done ms282 := by
  apply Done.branch 0 8 [257, 1281, 2305, 4353] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n279
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n280
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n281
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n281
def ms283 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 644, 2178]
theorem n283 : Done ms283 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok283
def ms284 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 644]
theorem n284 : Done ms284 := by
  apply Done.branch 1 7 [130, 2178, 4226] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n282
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n283
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n283
def ms285 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66]
theorem n285 : Done ms285 := by
  apply Done.branch 2 9 [516, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n278
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n284
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n284
def ms286 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 2114, 516, 2056, 528]
theorem n286 : Done ms286 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok286
def ms287 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 2114, 516, 2056, 656]
theorem n287 : Done ms287 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok287
def ms288 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 2114, 516, 2056]
theorem n288 : Done ms288 := by
  apply Done.branch 4 9 [528, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n286
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n287
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n287
def ms289 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 2114, 516, 2184]
theorem n289 : Done ms289 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok289
def ms290 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 2114, 516]
theorem n290 : Done ms290 := by
  apply Done.branch 3 11 [2056, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n288
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n289
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n289
def ms291 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 2114, 644]
theorem n291 : Done ms291 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok291
def ms292 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 2114]
theorem n292 : Done ms292 := by
  apply Done.branch 2 9 [516, 644, 772] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n290
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n291
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n291
def ms293 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128]
theorem n293 : Done ms293 := by
  apply Done.branch 1 6 [66, 2114, 4162] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n285
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n292
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n292
def ms294 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2064, 80, 1040, 514, 4112]
theorem n294 : Done ms294 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok294
def ms295 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2064, 80, 1040, 514, 4240]
theorem n295 : Done ms295 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok295
def ms296 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2064, 80, 1040, 514]
theorem n296 : Done ms296 := by
  apply Done.branch 4 12 [4112, 4240, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n294
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n295
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n295
def ms297 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2064, 80, 1040, 642]
theorem n297 : Done ms297 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok297
def ms298 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2064, 80, 1040]
theorem n298 : Done ms298 := by
  apply Done.branch 1 9 [514, 642, 770] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n296
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n297
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n297
def ms299 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2064, 80, 1168]
theorem n299 : Done ms299 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok299
def ms300 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2064, 80]
theorem n300 : Done ms300 := by
  apply Done.branch 4 10 [1040, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n298
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n299
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n299
def ms301 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2064, 1104]
theorem n301 : Done ms301 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok301
def ms302 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2064]
theorem n302 : Done ms302 := by
  apply Done.branch 4 6 [80, 1104, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n300
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n301
  · exact Done.rename 0xabc9876543120 (by decide +kernel) n301
def ms303 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2128]
theorem n303 : Done ms303 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok303
def ms304 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520, 2192]
theorem n304 : Done ms304 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok304
def ms305 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 520]
theorem n305 : Done ms305 := by
  apply Done.branch 4 11 [2064, 2128, 2192, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n302
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n303
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n304
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n304
def ms306 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132, 648]
theorem n306 : Done ms306 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok306
def ms307 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4132]
theorem n307 : Done ms307 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n305
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n306
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n306
def ms308 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080]
theorem n308 : Done ms308 := by
  apply Done.branch 5 12 [4128, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n293
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n307
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n307
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n307
def ms309 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 520, 528, 4097, 4224]
theorem n309 : Done ms309 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok309
def ms310 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 520, 528, 4097, 4226]
theorem n310 : Done ms310 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok310
def ms311 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 520, 528, 4097, 4232]
theorem n311 : Done ms311 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok311
def ms312 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 520, 528, 4097]
theorem n312 : Done ms312 := by
  apply Done.branch 7 12 [4224, 4226, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n309
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n310
  · exact Done.rename 0xcab9876543120 (by decide +kernel) n310
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n311
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n311
def ms313 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 520, 528, 4161]
theorem n313 : Done ms313 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok313
def ms314 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 520, 528, 4225]
theorem n314 : Done ms314 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok314
def ms315 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 520, 528]
theorem n315 : Done ms315 := by
  apply Done.branch 0 12 [4097, 4161, 4225, 4353] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n312
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n313
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n314
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n314
def ms316 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 520, 656]
theorem n316 : Done ms316 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok316
def ms317 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 520]
theorem n317 : Done ms317 := by
  apply Done.branch 4 9 [528, 656, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n315
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n316
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n316
def ms318 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084, 648]
theorem n318 : Done ms318 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok318
def ms319 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2084]
theorem n319 : Done ms319 := by
  apply Done.branch 3 9 [520, 648, 776] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n317
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n318
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n318
end EFLPairProofVijfVrij
