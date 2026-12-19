module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0002
public import EFL13.M33Three.Words16.Part0001
public import EFL13.M33Three.Words16.Part0002
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms192 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 1153, 2304, 2050, 1284]
theorem n192 : Done ms192 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok192
def ms193 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 1153, 2304, 2050]
theorem n193 : Done ms193 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n190
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n191
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n192
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n192
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n192
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n192
def ms194 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 1153, 2304, 2054]
theorem n194 : Done ms194 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok194
def ms195 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 1153, 2304]
theorem n195 : Done ms195 := by
  apply Done.branch 1 11 [2050, 2054, 2058, 2066, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n193
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n194
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n194
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n194
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n194
def ms196 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 1153, 2306]
theorem n196 : Done ms196 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok196
def ms197 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 1153, 2308]
theorem n197 : Done ms197 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok197
def ms198 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 1153]
theorem n198 : Done ms198 := by
  apply Done.branch 8 11 [2304, 2306, 2308, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n195
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n196
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n197
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n197
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n197
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n197
def ms199 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578]
theorem n199 : Done ms199 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n185
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n187
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n187
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n187
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n187
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n189
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n198
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n198
def ms200 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257]
theorem n200 : Done ms200 := by
  apply Done.branch 1 6 [66, 70, 74, 82, 98, 578, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n143
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n179
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n179
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n179
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n179
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n199
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n199
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n199
def ms201 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 129, 80, 160, 17, 34]
theorem n201 : Done ms201 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok201
def ms202 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 129, 80, 160, 17, 546]
theorem n202 : Done ms202 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok202
def ms203 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 129, 80, 160, 17]
theorem n203 : Done ms203 := by
  apply Done.branch 1 5 [34, 546, 1058, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n201
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n202
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n202
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n202
def ms204 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 129, 80, 160, 529]
theorem n204 : Done ms204 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok204
def ms205 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 129, 80, 160]
theorem n205 : Done ms205 := by
  apply Done.branch 0 4 [17, 529, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n203
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n204
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n204
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n204
def ms206 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 129, 80, 672]
theorem n206 : Done ms206 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok206
def ms207 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 129, 80]
theorem n207 : Done ms207 := by
  apply Done.branch 5 7 [160, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n205
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n206
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n206
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n206
def ms208 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 129, 592]
theorem n208 : Done ms208 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok208
def ms209 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 129]
theorem n209 : Done ms209 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n207
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n208
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n208
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n208
def ms210 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 137, 80]
theorem n210 : Done ms210 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok210
def ms211 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 137, 592]
theorem n211 : Done ms211 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok211
def ms212 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 137]
theorem n212 : Done ms212 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n210
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n211
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n211
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n211
def ms213 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 145, 96]
theorem n213 : Done ms213 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok213
def ms214 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 145, 608]
theorem n214 : Done ms214 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok214
def ms215 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 145]
theorem n215 : Done ms215 := by
  apply Done.branch 5 6 [96, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n213
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n214
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n214
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n214
def ms216 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 641, 144]
theorem n216 : Done ms216 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok216
def ms217 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 641, 1168]
theorem n217 : Done ms217 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok217
def ms218 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66, 641]
theorem n218 : Done ms218 := by
  apply Done.branch 4 7 [144, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n216
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n217
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n217
def ms219 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 66]
theorem n219 : Done ms219 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n209
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n212
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n215
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n215
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n218
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n218
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n218
def ms220 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 70, 137]
theorem n220 : Done ms220 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok220
def ms221 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 70, 145]
theorem n221 : Done ms221 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok221
def ms222 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 70, 641]
theorem n222 : Done ms222 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok222
def ms223 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 70]
theorem n223 : Done ms223 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n212
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n220
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n221
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n221
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n222
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n222
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n222
def ms224 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 82, 160, 33, 132]
theorem n224 : Done ms224 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok224
def ms225 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 82, 160, 33, 644]
theorem n225 : Done ms225 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok225
def ms226 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 82, 160, 33]
theorem n226 : Done ms226 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n224
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n225
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n225
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n225
def ms227 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 82, 160, 545]
theorem n227 : Done ms227 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok227
def ms228 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 82, 160]
theorem n228 : Done ms228 := by
  apply Done.branch 0 5 [33, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n226
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n227
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n227
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n227
def ms229 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 82, 161]
theorem n229 : Done ms229 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok229
def ms230 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 82, 672]
theorem n230 : Done ms230 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok230
def ms231 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 82]
theorem n231 : Done ms231 := by
  apply Done.branch 5 7 [160, 161, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n228
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n229
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n230
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n230
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n230
def ms232 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 578, 145]
theorem n232 : Done ms232 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok232
def ms233 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 578, 641]
theorem n233 : Done ms233 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok233
def ms234 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 578, 1153]
theorem n234 : Done ms234 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok234
def ms235 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266, 578]
theorem n235 : Done ms235 := by
  apply Done.branch 0 7 [129, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n218
  · exact Done.rename 0xcba9867542301 (by decide +kernel) n222
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n232
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n232
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n233
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n234
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n234
def ms236 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 266]
theorem n236 : Done ms236 := by
  apply Done.branch 1 6 [66, 70, 82, 98, 578, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n219
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n223
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n231
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n231
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n235
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n235
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n235
def ms237 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1025, 2049, 1280, 2304, 513]
theorem n237 : Done ms237 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok237
def ms238 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1025, 2049, 1280, 2304, 521]
theorem n238 : Done ms238 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok238
def ms239 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1025, 2049, 1280, 2304]
theorem n239 : Done ms239 := by
  apply Done.branch 0 9 [513, 521, 529, 545] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n237
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n238
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n238
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n238
def ms240 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1025, 2049, 1280, 2312]
theorem n240 : Done ms240 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok240
def ms241 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1025, 2049, 1280]
theorem n241 : Done ms241 := by
  apply Done.branch 8 11 [2304, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n239
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n240
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n240
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n240
def ms242 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1025, 2049, 1288]
theorem n242 : Done ms242 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok242
def ms243 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1025, 2049]
theorem n243 : Done ms243 := by
  apply Done.branch 8 10 [1280, 1288, 1296, 1312] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n241
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n242
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n242
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n242
def ms244 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1025, 2057]
theorem n244 : Done ms244 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok244
def ms245 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1025]
theorem n245 : Done ms245 := by
  apply Done.branch 0 11 [2049, 2057, 2065, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n243
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n244
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n244
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n244
def ms246 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66, 1033]
theorem n246 : Done ms246 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok246
def ms247 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 66]
theorem n247 : Done ms247 := by
  apply Done.branch 0 10 [1025, 1033, 1041, 1057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n245
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n246
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n246
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n246
def ms248 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 70, 1025]
theorem n248 : Done ms248 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok248
def ms249 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 70, 1033]
theorem n249 : Done ms249 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok249
def ms250 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 70]
theorem n250 : Done ms250 := by
  apply Done.branch 0 10 [1025, 1033, 1041, 1057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n248
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n249
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n249
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n249
def ms251 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 74, 18]
theorem n251 : Done ms251 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok251
def ms252 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 74, 1042]
theorem n252 : Done ms252 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok252
def ms253 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 74]
theorem n253 : Done ms253 := by
  apply Done.branch 1 4 [18, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n251
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n252
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n252
def ms254 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129, 1090]
theorem n254 : Done ms254 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok254
def ms255 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 261, 770, 129]
theorem n255 : Done ms255 := by
  apply Done.branch 1 6 [66, 70, 74, 82, 98, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n247
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n250
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n253
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n253
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n253
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n254
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n254
end EFLPairProof16
