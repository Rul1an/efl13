module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProofVijfVrij.Part0001
public import EFL13.M33Three.WordsVijfVrij.Part0001
@[expose] public section
namespace EFLPairProofVijfVrij
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms128 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2305]
theorem n128 : Done ms128 := by
  apply Done.branch 5 11 [2080, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n126
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n127
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n127
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n127
def ms129 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160, 2308]
theorem n129 : Done ms129 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok129
def ms130 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4160]
theorem n130 : Done ms130 := by
  apply Done.branch 8 11 [2304, 2305, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n125
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n128
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n129
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n129
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n129
def ms131 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4164, 33, 1280]
theorem n131 : Done ms131 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok131
def ms132 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4164, 33, 1282]
theorem n132 : Done ms132 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok132
def ms133 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4164, 33, 1288]
theorem n133 : Done ms133 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok133
def ms134 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4164, 33]
theorem n134 : Done ms134 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n131
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n132
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n132
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n133
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n133
def ms135 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4164, 2081]
theorem n135 : Done ms135 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok135
def ms136 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114, 4164]
theorem n136 : Done ms136 := by
  apply Done.branch 0 5 [33, 2081, 4129] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n134
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n135
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n135
def ms137 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152, 2114]
theorem n137 : Done ms137 := by
  apply Done.branch 6 12 [4160, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n130
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n136
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n136
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n136
def ms138 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1152]
theorem n138 : Done ms138 := by
  apply Done.branch 6 11 [2112, 2114, 2116, 2120, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n119
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n137
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n137
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n137
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n137
def ms139 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1154, 2305, 2176, 1056]
theorem n139 : Done ms139 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok139
def ms140 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1154, 2305, 2176, 1060]
theorem n140 : Done ms140 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok140
def ms141 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1154, 2305, 2176]
theorem n141 : Done ms141 := by
  apply Done.branch 5 10 [1056, 1060, 1064, 1072] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n139
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n140
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n140
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n140
def ms142 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1154, 2305, 2180]
theorem n142 : Done ms142 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok142
def ms143 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1154, 2305]
theorem n143 : Done ms143 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n141
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n142
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n142
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n142
def ms144 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1154, 2308, 4353]
theorem n144 : Done ms144 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok144
def ms145 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1154, 2308, 4360]
theorem n145 : Done ms145 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok145
def ms146 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1154, 2308]
theorem n146 : Done ms146 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9cba587643210 (by decide +kernel) n77
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n144
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n144
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n145
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n145
def ms147 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089, 1154]
theorem n147 : Done ms147 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcab9687543210 (by decide +kernel) n78
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n143
  · exact Done.rename 0xcba9867543201 (by decide +kernel) n143
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n146
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n146
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n146
def ms148 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544, 1089]
theorem n148 : Done ms148 := by
  apply Done.branch 7 10 [1152, 1154, 1156, 1160, 1168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n138
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n147
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n147
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n147
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n147
def ms149 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 544]
theorem n149 : Done ms149 := by
  apply Done.branch 6 10 [1088, 1089, 1090, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n80
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n148
  · exact Done.rename 0xcba9876543201 (by decide +kernel) n148
  · exact Done.rename 0xcba9876543021 (by decide +kernel) n148
  · exact Done.rename 0xcba9876540321 (by decide +kernel) n148
  · exact Done.rename 0xcba9876504321 (by decide +kernel) n148
def ms150 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4353, 1280, 4160]
theorem n150 : Done ms150 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok150
def ms151 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4353, 1280, 4162]
theorem n151 : Done ms151 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok151
def ms152 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4353, 1280]
theorem n152 : Done ms152 := by
  apply Done.branch 6 12 [4160, 4162, 4164, 4168, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n150
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n151
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n151
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n151
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n151
def ms153 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4353, 1282]
theorem n153 : Done ms153 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok153
def ms154 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4353]
theorem n154 : Done ms154 := by
  apply Done.branch 8 10 [1280, 1282, 1284, 1288, 1296] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n152
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n153
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n153
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n153
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n153
def ms155 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354, 768, 4128, 66, 1088]
theorem n155 : Done ms155 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok155
def ms156 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354, 768, 4128, 66, 1089]
theorem n156 : Done ms156 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok156
def ms157 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354, 768, 4128, 66, 1092]
theorem n157 : Done ms157 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok157
def ms158 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354, 768, 4128, 66]
theorem n158 : Done ms158 := by
  apply Done.branch 6 10 [1088, 1089, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n155
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n156
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n157
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n157
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n157
def ms159 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354, 768, 4128, 1090]
theorem n159 : Done ms159 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok159
def ms160 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354, 768, 4128]
theorem n160 : Done ms160 := by
  apply Done.branch 1 6 [66, 1090, 2114] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n158
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n159
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n159
def ms161 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354, 768, 4132]
theorem n161 : Done ms161 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok161
def ms162 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354, 768]
theorem n162 : Done ms162 := by
  apply Done.branch 5 12 [4128, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n160
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n161
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n161
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n161
def ms163 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354, 772]
theorem n163 : Done ms163 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok163
def ms164 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080, 4354]
theorem n164 : Done ms164 := by
  apply Done.branch 8 9 [768, 772, 776, 784] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n162
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n163
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n163
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n163
def ms165 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2080]
theorem n165 : Done ms165 := by
  apply Done.branch 8 12 [4352, 4353, 4354, 4356, 4360, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0x9cba587643210 (by decide +kernel) n99
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n154
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n164
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n164
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n164
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n164
def ms166 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128, 66, 2304, 1281]
theorem n166 : Done ms166 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok166
def ms167 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128, 66, 2304]
theorem n167 : Done ms167 := by
  apply Done.branch 0 8 [257, 1281, 4353] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xc9ba587643210 (by decide +kernel) n94
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n166
  · exact Done.rename 0xabc9876543210 (by decide +kernel) n166
def ms168 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128, 66, 2305]
theorem n168 : Done ms168 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok168
def ms169 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128, 66, 2308]
theorem n169 : Done ms169 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok169
def ms170 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128, 66]
theorem n170 : Done ms170 := by
  apply Done.branch 8 11 [2304, 2305, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n167
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n168
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n169
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n169
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n169
def ms171 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128, 1090, 2304]
theorem n171 : Done ms171 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok171
def ms172 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128, 1090, 2305]
theorem n172 : Done ms172 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok172
def ms173 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128, 1090, 2308]
theorem n173 : Done ms173 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok173
def ms174 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128, 1090]
theorem n174 : Done ms174 := by
  apply Done.branch 8 11 [2304, 2305, 2308, 2312, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n171
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n172
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n173
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n173
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n173
def ms175 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4128]
theorem n175 : Done ms175 := by
  apply Done.branch 1 6 [66, 1090, 4162] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n170
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n174
  · exact Done.rename 0xabc9876543210 (by decide +kernel) n174
def ms176 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4132, 1032, 72]
theorem n176 : Done ms176 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok176
def ms177 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4132, 1032, 2120]
theorem n177 : Done ms177 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok177
def ms178 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4132, 1032]
theorem n178 : Done ms178 := by
  apply Done.branch 3 6 [72, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n176
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n177
  · exact Done.rename 0xbca9876543120 (by decide +kernel) n177
def ms179 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4132, 1096]
theorem n179 : Done ms179 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok179
def ms180 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4132, 1288]
theorem n180 : Done ms180 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok180
def ms181 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082, 4132]
theorem n181 : Done ms181 := by
  apply Done.branch 3 10 [1032, 1096, 1160, 1288] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n178
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n179
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n179
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n180
def ms182 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640, 2082]
theorem n182 : Done ms182 := by
  apply Done.branch 5 12 [4128, 4132, 4136, 4144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n175
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n181
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n181
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n181
def ms183 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 640]
theorem n183 : Done ms183 := by
  apply Done.branch 5 11 [2080, 2082, 2084, 2088, 2096] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n165
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n182
  · exact Done.rename 0xcba9876543120 (by decide +kernel) n182
  · exact Done.rename 0xcba9876541320 (by decide +kernel) n182
  · exact Done.rename 0xcba9876514320 (by decide +kernel) n182
def ms184 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1088, 2176]
theorem n184 : Done ms184 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok184
def ms185 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1088, 2177]
theorem n185 : Done ms185 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok185
def ms186 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1088, 2180]
theorem n186 : Done ms186 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok186
def ms187 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1088]
theorem n187 : Done ms187 := by
  apply Done.branch 7 11 [2176, 2177, 2180, 2184, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n184
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n185
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n186
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n186
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n186
def ms188 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1089]
theorem n188 : Done ms188 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok188
def ms189 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48, 1092]
theorem n189 : Done ms189 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok189
def ms190 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 48]
theorem n190 : Done ms190 := by
  apply Done.branch 6 10 [1088, 1089, 1092, 1096, 1104] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n187
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n188
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n189
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n189
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n189
def ms191 : List Nat := [31, 480, 1536, 6144, 2560, 5120, 3072, 4608, 545, 576, 1056, 642, 768, 36, 1026, 66, 40, 258, 2096, 1025]
theorem n191 : Done ms191 := by
  exact Done.leaf (by decide +kernel) EFLWordsVijfVrij.ok191
end EFLPairProofVijfVrij
