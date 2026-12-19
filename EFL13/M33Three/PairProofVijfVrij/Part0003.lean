module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0002
public import EFL13.M33Three.WordsVijfVrij.Part0001
public import EFL13.M33Three.WordsVijfVrij.Part0002
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms192 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 2096, 1089]
theorem n192 : Done ms192 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok192
def ms193 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 2096, 1153]
theorem n193 : Done ms193 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok193
def ms194 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 2096]
theorem n194 : Done ms194 := by
  apply Done.branch 0 10 [1025, 1089, 1281, 1153] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n191
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n192
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n192
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n193
def ms195 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258]
theorem n195 : Done ms195 := by
  apply Done.branch 4 5 [48, 2096, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n190
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n194
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n194
def ms196 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 2306, 4160]
theorem n196 : Done ms196 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok196
def ms197 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 2306, 4161]
theorem n197 : Done ms197 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok197
def ms198 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 2306, 4164]
theorem n198 : Done ms198 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok198
def ms199 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 2306, 4176]
theorem n199 : Done ms199 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok199
def ms200 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 2306]
theorem n200 : Done ms200 := by
  apply Done.branch 6 12 [4160, 4161, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n196
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n197
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n198
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n198
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n199
def ms201 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40]
theorem n201 : Done ms201 := by
  apply Done.branch 1 8 [258, 2306, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n195
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n200
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n200
def ms202 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 2088, 48, 2112]
theorem n202 : Done ms202 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok202
def ms203 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 2088, 48, 2113]
theorem n203 : Done ms203 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok203
def ms204 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 2088, 48, 2116]
theorem n204 : Done ms204 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok204
def ms205 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 2088, 48]
theorem n205 : Done ms205 := by
  apply Done.branch 6 11 [2112, 2113, 2116, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n202
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n203
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n204
  · exact Done.rename 0xcba9876523410 (by decide +kernel) n204
def ms206 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 2088, 4144]
theorem n206 : Done ms206 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok206
def ms207 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 2088]
theorem n207 : Done ms207 := by
  apply Done.branch 4 5 [48, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n205
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n206
def ms208 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66]
theorem n208 : Done ms208 := by
  apply Done.branch 3 5 [40, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n201
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n207
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n207
def ms209 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080, 40, 258, 4224]
theorem n209 : Done ms209 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok209
def ms210 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080, 40, 258, 4225]
theorem n210 : Done ms210 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok210
def ms211 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080, 40, 258, 4228]
theorem n211 : Done ms211 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok211
def ms212 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080, 40, 258, 4240]
theorem n212 : Done ms212 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok212
def ms213 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080, 40, 258]
theorem n213 : Done ms213 := by
  apply Done.branch 7 12 [4224, 4225, 4228, 4232, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n209
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n210
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n211
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n211
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n212
def ms214 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080, 40, 4354]
theorem n214 : Done ms214 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok214
def ms215 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080, 40]
theorem n215 : Done ms215 := by
  apply Done.branch 1 8 [258, 4354] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n213
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n214
def ms216 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080, 4136]
theorem n216 : Done ms216 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok216
def ms217 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2080]
theorem n217 : Done ms217 := by
  apply Done.branch 3 5 [40, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n215
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n216
def ms218 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114, 2088]
theorem n218 : Done ms218 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok218
def ms219 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 2114]
theorem n219 : Done ms219 := by
  apply Done.branch 5 11 [2080, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n217
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n218
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n218
def ms220 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026]
theorem n220 : Done ms220 := by
  apply Done.branch 1 6 [66, 2114, 4162] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n208
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n219
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n219
def ms221 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1090, 72]
theorem n221 : Done ms221 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok221
def ms222 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1090, 2120]
theorem n222 : Done ms222 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok222
def ms223 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1090]
theorem n223 : Done ms223 := by
  apply Done.branch 3 6 [72, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n221
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n222
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n222
def ms224 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36]
theorem n224 : Done ms224 := by
  apply Done.branch 1 10 [1026, 1090, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n220
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n223
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n223
def ms225 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 2084, 1026, 2050, 4097]
theorem n225 : Done ms225 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok225
def ms226 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 2084, 1026, 2050, 4161]
theorem n226 : Done ms226 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok226
def ms227 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 2084, 1026, 2050, 4225]
theorem n227 : Done ms227 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok227
def ms228 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 2084, 1026, 2050]
theorem n228 : Done ms228 := by
  apply Done.branch 0 12 [4097, 4161, 4353, 4225] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n225
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n226
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n226
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n227
def ms229 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 2084, 1026, 2114]
theorem n229 : Done ms229 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok229
def ms230 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 2084, 1026]
theorem n230 : Done ms230 := by
  apply Done.branch 1 11 [2050, 2114, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n228
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n229
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n229
def ms231 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 2084, 1090]
theorem n231 : Done ms231 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok231
def ms232 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 2084]
theorem n232 : Done ms232 := by
  apply Done.branch 1 10 [1026, 1090, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n230
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n231
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n231
def ms233 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768]
theorem n233 : Done ms233 := by
  apply Done.branch 2 5 [36, 2084, 4132] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n224
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n232
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n232
def ms234 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772, 40, 80, 1040, 144]
theorem n234 : Done ms234 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok234
def ms235 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772, 40, 80, 1040, 2192]
theorem n235 : Done ms235 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok235
def ms236 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772, 40, 80, 1040]
theorem n236 : Done ms236 := by
  apply Done.branch 4 7 [144, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n234
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n235
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n235
def ms237 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772, 40, 80, 1168]
theorem n237 : Done ms237 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok237
def ms238 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772, 40, 80]
theorem n238 : Done ms238 := by
  apply Done.branch 4 10 [1040, 1168, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n236
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n237
  · exact Done.rename 0xcba9786543120 (by decide +kernel) n237
def ms239 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772, 40, 1104]
theorem n239 : Done ms239 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok239
def ms240 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772, 40, 2128]
theorem n240 : Done ms240 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok240
def ms241 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772, 40]
theorem n241 : Done ms241 := by
  apply Done.branch 4 6 [80, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n238
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n239
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n240
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n240
def ms242 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772, 2088]
theorem n242 : Done ms242 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok242
def ms243 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 772]
theorem n243 : Done ms243 := by
  apply Done.branch 3 5 [40, 2088, 4136] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n241
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n242
  · exact Done.rename 0xbca9876543210 (by decide +kernel) n242
def ms244 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642]
theorem n244 : Done ms244 := by
  apply Done.branch 8 9 [768, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n233
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n243
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n243
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n243
def ms245 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056]
theorem n245 : Done ms245 := by
  apply Done.branch 7 9 [640, 642, 644, 648, 656] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n183
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n244
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n244
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n244
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n244
def ms246 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1088, 2176]
theorem n246 : Done ms246 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok246
def ms247 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1088, 2177]
theorem n247 : Done ms247 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok247
def ms248 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1088, 2180]
theorem n248 : Done ms248 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok248
def ms249 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1088]
theorem n249 : Done ms249 := by
  apply Done.branch 7 11 [2176, 2177, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n246
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n247
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n248
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n248
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n248
def ms250 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1089]
theorem n250 : Done ms250 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok250
def ms251 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528, 1092]
theorem n251 : Done ms251 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok251
def ms252 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 528]
theorem n252 : Done ms252 := by
  apply Done.branch 6 10 [1088, 1089, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n249
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n250
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n251
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n251
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n251
def ms253 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 656, 65]
theorem n253 : Done ms253 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok253
def ms254 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 656, 1089]
theorem n254 : Done ms254 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok254
def ms255 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1058, 2080, 4128, 66, 516, 2050, 520, 4098, 656, 2113]
theorem n255 : Done ms255 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok255
end EFLPairProofVijfVrij
