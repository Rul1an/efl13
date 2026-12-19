module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0001
public import EFL13.M33Three.PairProof18.Part0002
public import EFL13.M33Three.Words18.Part0001
public import EFL13.M33Three.Words18.Part0002
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms192 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 1288, 2178]
theorem n192 : Done ms192 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok192
def ms193 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 1288, 2306]
theorem n193 : Done ms193 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok193
def ms194 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 1288]
theorem n194 : Done ms194 := by
  apply Done.branch 1 11 [2050, 2066, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n190
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n191
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n192
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n193
def ms195 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129]
theorem n195 : Done ms195 := by
  apply Done.branch 3 8 [264, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n189
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n194
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n194
def ms196 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 161, 257, 272]
theorem n196 : Done ms196 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok196
def ms197 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 161, 257, 274]
theorem n197 : Done ms197 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok197
def ms198 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 161, 257, 784]
theorem n198 : Done ms198 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok198
def ms199 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 161, 257, 1296]
theorem n199 : Done ms199 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok199
def ms200 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 161, 257]
theorem n200 : Done ms200 := by
  apply Done.branch 4 8 [272, 274, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n196
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n197
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n198
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n199
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n199
def ms201 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 161, 1281]
theorem n201 : Done ms201 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok201
def ms202 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 161]
theorem n202 : Done ms202 := by
  apply Done.branch 0 8 [257, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n200
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n201
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n201
def ms203 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 1153, 2050]
theorem n203 : Done ms203 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok203
def ms204 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 1153, 2066]
theorem n204 : Done ms204 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok204
def ms205 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 1153, 2178]
theorem n205 : Done ms205 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok205
def ms206 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 1153, 2306]
theorem n206 : Done ms206 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok206
def ms207 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 1153]
theorem n207 : Done ms207 := by
  apply Done.branch 1 11 [2050, 2066, 2178, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n203
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n204
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n205
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n206
def ms208 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521]
theorem n208 : Done ms208 := by
  apply Done.branch 0 7 [129, 161, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n195
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n202
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n207
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n207
def ms209 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6]
theorem n209 : Done ms209 := by
  apply Done.branch 0 3 [9, 137, 265, 521, 1033, 2057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876453201 (by decide +kernel) n111
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n178
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n178
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n208
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n208
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n208
def ms210 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257, 80, 144, 264, 65]
theorem n210 : Done ms210 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok210
def ms211 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257, 80, 144, 264, 97]
theorem n211 : Done ms211 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok211
def ms212 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257, 80, 144, 264, 577]
theorem n212 : Done ms212 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok212
def ms213 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257, 80, 144, 264]
theorem n213 : Done ms213 := by
  apply Done.branch 0 6 [65, 97, 577, 1089, 2113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n210
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n211
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n212
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n212
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n212
def ms214 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257, 80, 144, 776]
theorem n214 : Done ms214 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok214
def ms215 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257, 80, 144]
theorem n215 : Done ms215 := by
  apply Done.branch 3 8 [264, 776, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n213
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n214
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n214
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n214
def ms216 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257, 80, 656]
theorem n216 : Done ms216 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok216
def ms217 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257, 80]
theorem n217 : Done ms217 := by
  apply Done.branch 4 7 [144, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n215
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n216
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n216
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n216
def ms218 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257, 592]
theorem n218 : Done ms218 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok218
def ms219 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 257]
theorem n219 : Done ms219 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n217
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n218
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n218
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n218
def ms220 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 265]
theorem n220 : Done ms220 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok220
def ms221 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288, 769]
theorem n221 : Done ms221 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok221
def ms222 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 288]
theorem n222 : Done ms222 := by
  apply Done.branch 0 8 [257, 265, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n219
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n220
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n221
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n221
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n221
def ms223 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 289, 80]
theorem n223 : Done ms223 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok223
def ms224 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 289, 592]
theorem n224 : Done ms224 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok224
def ms225 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 289]
theorem n225 : Done ms225 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n223
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n224
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n224
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n224
def ms226 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 800, 257, 264]
theorem n226 : Done ms226 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok226
def ms227 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 800, 257, 1288]
theorem n227 : Done ms227 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok227
def ms228 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 800, 257]
theorem n228 : Done ms228 := by
  apply Done.branch 3 8 [264, 1288, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n226
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n227
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n227
def ms229 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 800, 265]
theorem n229 : Done ms229 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok229
def ms230 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 800, 1281]
theorem n230 : Done ms230 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok230
def ms231 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134, 800]
theorem n231 : Done ms231 := by
  apply Done.branch 0 8 [257, 265, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n228
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n229
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n230
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n230
def ms232 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 134]
theorem n232 : Done ms232 := by
  apply Done.branch 5 8 [288, 289, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n222
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n225
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n231
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n231
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n231
def ms233 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 18, 9, 1032]
theorem n233 : Done ms233 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok233
def ms234 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 18, 9, 1160]
theorem n234 : Done ms234 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok234
def ms235 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 18, 9]
theorem n235 : Done ms235 := by
  apply Done.branch 3 10 [1032, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n233
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n234
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n234
def ms236 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 18, 137]
theorem n236 : Done ms236 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok236
def ms237 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 18, 521]
theorem n237 : Done ms237 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok237
def ms238 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 18, 1033]
theorem n238 : Done ms238 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok238
def ms239 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 18]
theorem n239 : Done ms239 := by
  apply Done.branch 0 3 [9, 137, 265, 521, 1033, 2057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n235
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n236
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n236
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n237
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n238
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n238
def ms240 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 146, 257]
theorem n240 : Done ms240 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok240
def ms241 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 146, 265]
theorem n241 : Done ms241 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok241
def ms242 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 146, 769]
theorem n242 : Done ms242 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok242
def ms243 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 146, 1281]
theorem n243 : Done ms243 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok243
def ms244 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 146]
theorem n244 : Done ms244 := by
  apply Done.branch 0 8 [257, 265, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n240
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n241
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n242
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n243
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n243
def ms245 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 1042, 2056]
theorem n245 : Done ms245 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok245
def ms246 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 1042, 2057]
theorem n246 : Done ms246 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok246
def ms247 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 1042, 2184]
theorem n247 : Done ms247 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok247
def ms248 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260, 1042]
theorem n248 : Done ms248 := by
  apply Done.branch 3 11 [2056, 2057, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n245
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n246
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n247
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n247
def ms249 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 260]
theorem n249 : Done ms249 := by
  apply Done.branch 1 4 [18, 146, 274, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n239
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n244
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n244
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n248
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n248
def ms250 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 1284, 1032, 2056]
theorem n250 : Done ms250 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok250
def ms251 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 1284, 1032, 2057]
theorem n251 : Done ms251 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok251
def ms252 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 1284, 1032, 2184]
theorem n252 : Done ms252 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok252
def ms253 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 1284, 1032, 2312]
theorem n253 : Done ms253 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok253
def ms254 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 1284, 1032]
theorem n254 : Done ms254 := by
  apply Done.branch 3 11 [2056, 2057, 2184, 2312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n250
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n251
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n252
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n253
def ms255 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 518, 33, 132, 1284, 1033]
theorem n255 : Done ms255 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok255
end EFLPairProof18
