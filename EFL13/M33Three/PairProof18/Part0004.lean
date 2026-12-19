module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0002
public import EFL13.M33Three.PairProof18.Part0003
public import EFL13.M33Three.Words18.Part0002
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms256 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 1284, 1160]
theorem n256 : Done ms256 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok256
def ms257 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 1284]
theorem n257 : Done ms257 := by
  apply Done.branch 3 10 [1032, 1033, 1160] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n254
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n255
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n256
def ms258 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132]
theorem n258 : Done ms258 := by
  apply Done.branch 2 8 [260, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n249
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n257
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n257
def ms259 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 1156, 2308]
theorem n259 : Done ms259 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok259
def ms260 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 1156]
theorem n260 : Done ms260 := by
  apply Done.branch 2 8 [260, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n257
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n259
def ms261 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33]
theorem n261 : Done ms261 := by
  apply Done.branch 2 7 [132, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n258
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n260
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n260
def ms262 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 97, 132, 260, 18]
theorem n262 : Done ms262 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok262
def ms263 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 97, 132, 260, 146]
theorem n263 : Done ms263 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok263
def ms264 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 97, 132, 260, 1042]
theorem n264 : Done ms264 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok264
def ms265 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 97, 132, 260]
theorem n265 : Done ms265 := by
  apply Done.branch 1 4 [18, 146, 274, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n262
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n263
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n263
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n264
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n264
def ms266 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 97, 132, 1284]
theorem n266 : Done ms266 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok266
def ms267 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 97, 132]
theorem n267 : Done ms267 := by
  apply Done.branch 2 8 [260, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n265
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n266
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n266
def ms268 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 97, 1156]
theorem n268 : Done ms268 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok268
def ms269 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 97]
theorem n269 : Done ms269 := by
  apply Done.branch 2 7 [132, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n267
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n268
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n268
def ms270 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 161, 260, 258]
theorem n270 : Done ms270 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok270
def ms271 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 161, 260, 274]
theorem n271 : Done ms271 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok271
def ms272 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 161, 260, 1282]
theorem n272 : Done ms272 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok272
def ms273 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 161, 260]
theorem n273 : Done ms273 := by
  apply Done.branch 1 8 [258, 274, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n270
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n271
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n272
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n272
def ms274 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 161, 1284]
theorem n274 : Done ms274 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok274
def ms275 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 161]
theorem n275 : Done ms275 := by
  apply Done.branch 2 8 [260, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n273
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n274
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n274
def ms276 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 545, 132, 288]
theorem n276 : Done ms276 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok276
def ms277 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 545, 132, 1312]
theorem n277 : Done ms277 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok277
def ms278 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 545, 132]
theorem n278 : Done ms278 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n276
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n277
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n277
def ms279 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 545, 1156]
theorem n279 : Done ms279 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok279
def ms280 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 545]
theorem n280 : Done ms280 := by
  apply Done.branch 2 7 [132, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n278
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n279
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n279
def ms281 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 1057, 1032, 2050]
theorem n281 : Done ms281 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok281
def ms282 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 1057, 1032, 2066]
theorem n282 : Done ms282 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok282
def ms283 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 1057, 1032, 2178]
theorem n283 : Done ms283 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok283
def ms284 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 1057, 1032]
theorem n284 : Done ms284 := by
  apply Done.branch 1 11 [2050, 2066, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n281
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n282
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n283
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n283
def ms285 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 1057, 1160]
theorem n285 : Done ms285 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok285
def ms286 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 1057]
theorem n286 : Done ms286 := by
  apply Done.branch 3 10 [1032, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n284
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n285
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n285
def ms287 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518]
theorem n287 : Done ms287 := by
  apply Done.branch 0 5 [33, 97, 161, 289, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n261
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n269
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n275
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n275
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n280
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n286
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n286
def ms288 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74]
theorem n288 : Done ms288 := by
  apply Done.branch 1 2 [6, 134, 262, 518, 1030, 2054] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n209
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n232
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n232
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n287
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n287
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n287
def ms289 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5]
theorem n289 : Done ms289 := by
  apply Done.branch 1 3 [10, 74, 138, 266, 522, 1034, 2058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n160
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n288
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n288
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n288
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n288
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n288
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n288
def ms290 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 288, 129, 258]
theorem n290 : Done ms290 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok290
def ms291 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 288, 129, 262]
theorem n291 : Done ms291 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok291
def ms292 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 288, 129, 770]
theorem n292 : Done ms292 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok292
def ms293 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 288, 129]
theorem n293 : Done ms293 := by
  apply Done.branch 1 8 [258, 262, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n290
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n291
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n292
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n292
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n292
def ms294 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 288, 137]
theorem n294 : Done ms294 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok294
def ms295 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 288, 641]
theorem n295 : Done ms295 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok295
def ms296 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 288]
theorem n296 : Done ms296 := by
  apply Done.branch 0 7 [129, 137, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n293
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n294
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n295
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n295
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n295
def ms297 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 800, 160]
theorem n297 : Done ms297 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok297
def ms298 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 800, 1184]
theorem n298 : Done ms298 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok298
def ms299 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144, 800]
theorem n299 : Done ms299 := by
  apply Done.branch 5 7 [160, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n297
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n298
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n298
def ms300 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 144]
theorem n300 : Done ms300 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n296
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n299
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n299
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n299
def ms301 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 656, 160, 272, 257]
theorem n301 : Done ms301 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok301
def ms302 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 656, 160, 272, 265]
theorem n302 : Done ms302 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok302
def ms303 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 656, 160, 272, 769]
theorem n303 : Done ms303 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok303
def ms304 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 656, 160, 272, 1281]
theorem n304 : Done ms304 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok304
def ms305 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 656, 160, 272]
theorem n305 : Done ms305 := by
  apply Done.branch 0 8 [257, 265, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n301
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n302
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n303
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n304
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n304
def ms306 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 656, 160]
theorem n306 : Done ms306 := by
  apply Done.branch 4 8 [272, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n305
  · exact Done.rename 0xcb9a876452301 (by decide +kernel) n298
  · exact Done.rename 0xc9ba876452301 (by decide +kernel) n298
def ms307 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 656, 1184]
theorem n307 : Done ms307 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok307
def ms308 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33, 656]
theorem n308 : Done ms308 := by
  apply Done.branch 5 7 [160, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n306
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n307
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n307
def ms309 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 33]
theorem n309 : Done ms309 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n300
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n308
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n308
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n308
def ms310 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 161, 272, 258]
theorem n310 : Done ms310 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok310
def ms311 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 161, 272, 262]
theorem n311 : Done ms311 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok311
def ms312 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 161, 272, 770]
theorem n312 : Done ms312 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok312
def ms313 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 161, 272]
theorem n313 : Done ms313 := by
  apply Done.branch 1 8 [258, 262, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n310
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n311
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n312
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n312
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n312
def ms314 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 161, 784]
theorem n314 : Done ms314 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok314
def ms315 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 161]
theorem n315 : Done ms315 := by
  apply Done.branch 4 8 [272, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n313
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n314
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n314
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n314
def ms316 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545, 160, 288, 520, 1026]
theorem n316 : Done ms316 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok316
def ms317 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545, 160, 288, 520, 1030]
theorem n317 : Done ms317 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok317
def ms318 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545, 160, 288, 520, 1154]
theorem n318 : Done ms318 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok318
def ms319 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 69, 74, 18, 545, 160, 288, 520]
theorem n319 : Done ms319 := by
  apply Done.branch 1 10 [1026, 1030, 1154, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n316
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n317
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n318
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n318
end EFLPairProof18
