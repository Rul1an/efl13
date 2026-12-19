module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0001
public import EFL13.M33Three.PairProof16.Part0002
public import EFL13.M33Three.PairProof16.Part0003
public import EFL13.M33Three.Words16.Part0002
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms256 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 137, 18, 288, 34]
theorem n256 : Done ms256 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok256
def ms257 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 137, 18, 288, 98]
theorem n257 : Done ms257 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok257
def ms258 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 137, 18, 288, 1058]
theorem n258 : Done ms258 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok258
def ms259 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 137, 18, 288]
theorem n259 : Done ms259 := by
  apply Done.branch 1 5 [34, 98, 1058, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n256
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n257
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n258
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n258
def ms260 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 137, 18, 1312]
theorem n260 : Done ms260 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok260
def ms261 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 137, 18]
theorem n261 : Done ms261 := by
  apply Done.branch 5 8 [288, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n259
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n260
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n260
def ms262 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 137, 82]
theorem n262 : Done ms262 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok262
def ms263 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 137, 1042]
theorem n263 : Done ms263 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok263
def ms264 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 137]
theorem n264 : Done ms264 := by
  apply Done.branch 1 4 [18, 82, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n261
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n262
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n263
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n263
def ms265 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 641, 66, 1025]
theorem n265 : Done ms265 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok265
def ms266 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 641, 66, 1033]
theorem n266 : Done ms266 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok266
def ms267 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 641, 66]
theorem n267 : Done ms267 := by
  apply Done.branch 0 10 [1025, 1033, 1041, 1057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n265
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n266
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n266
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n266
def ms268 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 641, 70]
theorem n268 : Done ms268 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok268
def ms269 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 641, 74]
theorem n269 : Done ms269 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok269
def ms270 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 641, 1090]
theorem n270 : Done ms270 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok270
def ms271 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 641]
theorem n271 : Done ms271 := by
  apply Done.branch 1 6 [66, 70, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n267
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n268
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n269
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n269
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n269
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n270
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n270
def ms272 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 1153, 2112]
theorem n272 : Done ms272 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok272
def ms273 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 1153, 2114]
theorem n273 : Done ms273 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok273
def ms274 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 1153, 2116]
theorem n274 : Done ms274 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok274
def ms275 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 1153, 2120]
theorem n275 : Done ms275 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok275
def ms276 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 1153]
theorem n276 : Done ms276 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n272
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n273
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n274
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n275
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n275
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n275
def ms277 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770]
theorem n277 : Done ms277 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n255
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n264
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n264
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n264
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n271
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n276
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n276
def ms278 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261]
theorem n278 : Done ms278 := by
  apply Done.branch 1 8 [258, 266, 274, 290, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n179
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n236
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n236
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n236
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n277
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n277
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n277
def ms279 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 129, 1282, 2112, 2176]
theorem n279 : Done ms279 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok279
def ms280 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 129, 1282, 2112, 2180]
theorem n280 : Done ms280 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok280
def ms281 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 129, 1282, 2112]
theorem n281 : Done ms281 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n279
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n280
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n280
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n280
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n280
def ms282 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 129, 1282, 2116]
theorem n282 : Done ms282 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok282
def ms283 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 129, 1282]
theorem n283 : Done ms283 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n281
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n282
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n282
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n282
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n282
def ms284 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 129]
theorem n284 : Done ms284 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n102
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n247
  · exact Done.rename 0xcba9876542301 (by decide +kernel) n247
  · exact Done.rename 0xcba9876524301 (by decide +kernel) n247
  · exact Done.rename 0xcba9876254301 (by decide +kernel) n247
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n283
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n283
def ms285 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 133, 1282, 2176]
theorem n285 : Done ms285 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok285
def ms286 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 133, 1282, 2184]
theorem n286 : Done ms286 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok286
def ms287 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 133, 1282]
theorem n287 : Done ms287 := by
  apply Done.branch 7 11 [2176, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n285
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n286
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n286
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n286
def ms288 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 133]
theorem n288 : Done ms288 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n169
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n250
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n253
  · exact Done.rename 0xcba9867524301 (by decide +kernel) n253
  · exact Done.rename 0xcba9867254301 (by decide +kernel) n253
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n287
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n287
def ms289 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 1153, 2050, 2112, 262]
theorem n289 : Done ms289 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok289
def ms290 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 1153, 2050, 2112, 1282]
theorem n290 : Done ms290 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok290
def ms291 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 1153, 2050, 2112]
theorem n291 : Done ms291 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcb9a867543201 (by decide +kernel) n180
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n289
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n289
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n289
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n289
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n290
def ms292 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 1153, 2050, 2116]
theorem n292 : Done ms292 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok292
def ms293 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 1153, 2050]
theorem n293 : Done ms293 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n291
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n292
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n292
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n292
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n292
def ms294 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 1153, 2054]
theorem n294 : Done ms294 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok294
def ms295 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 1153, 2306]
theorem n295 : Done ms295 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok295
def ms296 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66, 1153]
theorem n296 : Done ms296 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n293
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n294
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n294
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n294
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n294
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n295
def ms297 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 66]
theorem n297 : Done ms297 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n284
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n288
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n288
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n288
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n288
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n296
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n296
def ms298 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 70, 1282, 2112, 2176]
theorem n298 : Done ms298 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok298
def ms299 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 70, 1282, 2112, 2177]
theorem n299 : Done ms299 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok299
def ms300 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 70, 1282, 2112, 2180]
theorem n300 : Done ms300 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok300
def ms301 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 70, 1282, 2112, 2184]
theorem n301 : Done ms301 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok301
def ms302 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 70, 1282, 2112]
theorem n302 : Done ms302 := by
  apply Done.branch 7 11 [2176, 2177, 2180, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n298
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n299
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n300
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n301
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n301
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n301
def ms303 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 70, 1282, 2120]
theorem n303 : Done ms303 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok303
def ms304 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 70, 1282]
theorem n304 : Done ms304 := by
  apply Done.branch 6 11 [2112, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n302
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n303
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n303
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n303
def ms305 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 70]
theorem n305 : Done ms305 := by
  apply Done.branch 1 8 [258, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n187
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n264
  · exact Done.rename 0xcba9867524301 (by decide +kernel) n264
  · exact Done.rename 0xcba9867254301 (by decide +kernel) n264
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n304
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n304
def ms306 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 578, 129, 1282]
theorem n306 : Done ms306 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok306
def ms307 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 578, 129]
theorem n307 : Done ms307 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9768543210 (by decide +kernel) n136
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n267
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n267
  · exact Done.rename 0xcba9867524301 (by decide +kernel) n267
  · exact Done.rename 0xcba9867254301 (by decide +kernel) n267
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n306
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n306
def ms308 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 578, 133, 1282]
theorem n308 : Done ms308 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok308
def ms309 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 578, 133]
theorem n309 : Done ms309 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n176
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n268
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n269
  · exact Done.rename 0xcba9867524301 (by decide +kernel) n269
  · exact Done.rename 0xcba9867254301 (by decide +kernel) n269
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n308
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n308
def ms310 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 578, 1153, 2050]
theorem n310 : Done ms310 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok310
def ms311 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 578, 1153, 2054]
theorem n311 : Done ms311 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok311
def ms312 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 578, 1153, 2306]
theorem n312 : Done ms312 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok312
def ms313 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 578, 1153]
theorem n313 : Done ms313 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n310
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n311
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n311
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n311
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n311
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n312
def ms314 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 578]
theorem n314 : Done ms314 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n307
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n309
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n309
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n309
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n309
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n313
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n313
def ms315 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090, 2176, 2049, 262]
theorem n315 : Done ms315 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok315
def ms316 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090, 2176, 2049, 2306]
theorem n316 : Done ms316 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok316
def ms317 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090, 2176, 2049]
theorem n317 : Done ms317 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n193
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n315
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n315
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n315
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n315
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n316
def ms318 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090, 2176, 2053]
theorem n318 : Done ms318 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok318
def ms319 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 769, 1090, 2176]
theorem n319 : Done ms319 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n317
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n318
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n318
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n318
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n318
end EFLPairProof16
