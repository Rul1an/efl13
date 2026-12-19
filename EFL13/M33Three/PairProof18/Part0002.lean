module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof18.Part0001
public import EFL13.M33Three.Words18.Part0001
@[expose] public section
namespace EFLPairProof18
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms128 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 530, 1168]
theorem n128 : Done ms128 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok128
def ms129 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73, 530]
theorem n129 : Done ms129 := by
  apply Done.branch 4 7 [144, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n127
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n128
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n128
def ms130 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 73]
theorem n130 : Done ms130 := by
  apply Done.branch 1 4 [18, 146, 274, 530, 1042, 2066] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n120
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n124
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n124
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n129
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n129
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n129
def ms131 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137, 272, 160, 258, 80]
theorem n131 : Done ms131 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok131
def ms132 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137, 272, 160, 258, 592]
theorem n132 : Done ms132 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok132
def ms133 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137, 272, 160, 258]
theorem n133 : Done ms133 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n131
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n132
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n132
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n132
def ms134 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137, 272, 160, 770]
theorem n134 : Done ms134 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok134
def ms135 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137, 272, 160]
theorem n135 : Done ms135 := by
  apply Done.branch 1 8 [258, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n133
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n134
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n134
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n134
def ms136 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137, 272, 672]
theorem n136 : Done ms136 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok136
def ms137 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137, 272]
theorem n137 : Done ms137 := by
  apply Done.branch 5 7 [160, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n135
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n136
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n136
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n136
def ms138 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137, 274]
theorem n138 : Done ms138 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok138
def ms139 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137, 784]
theorem n139 : Done ms139 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok139
def ms140 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 137]
theorem n140 : Done ms140 := by
  apply Done.branch 4 8 [272, 274, 784, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n137
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n138
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n139
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n139
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n139
def ms141 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1152, 2304, 576]
theorem n141 : Done ms141 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok141
def ms142 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1152, 2304, 592]
theorem n142 : Done ms142 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok142
def ms143 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1152, 2304]
theorem n143 : Done ms143 := by
  apply Done.branch 6 9 [576, 592, 608] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n141
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n142
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n142
def ms144 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1152, 2305]
theorem n144 : Done ms144 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok144
def ms145 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1152, 2308]
theorem n145 : Done ms145 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok145
def ms146 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1152, 2320]
theorem n146 : Done ms146 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok146
def ms147 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1152]
theorem n147 : Done ms147 := by
  apply Done.branch 8 11 [2304, 2305, 2306, 2308, 2312, 2320, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n143
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n144
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n144
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n145
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n145
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n146
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n146
def ms148 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1153]
theorem n148 : Done ms148 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok148
def ms149 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1156, 136, 2052, 1026]
theorem n149 : Done ms149 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok149
def ms150 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1156, 136, 2052, 1042]
theorem n150 : Done ms150 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok150
def ms151 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1156, 136, 2052, 1282]
theorem n151 : Done ms151 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok151
def ms152 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1156, 136, 2052]
theorem n152 : Done ms152 := by
  apply Done.branch 1 10 [1026, 1042, 1282] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n149
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n150
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n151
def ms153 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1156, 136, 2308]
theorem n153 : Done ms153 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok153
def ms154 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1156, 136]
theorem n154 : Done ms154 := by
  apply Done.branch 2 11 [2052, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n152
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n153
def ms155 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1156, 2184]
theorem n155 : Done ms155 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok155
def ms156 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1156]
theorem n156 : Done ms156 := by
  apply Done.branch 3 7 [136, 2184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n154
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n155
def ms157 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521, 1168]
theorem n157 : Done ms157 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok157
def ms158 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70, 521]
theorem n158 : Done ms158 := by
  apply Done.branch 7 10 [1152, 1153, 1154, 1156, 1160, 1168, 1184] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n147
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n148
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n148
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n156
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n156
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n157
  · exact Done.rename 0xc876ba9452301 (by decide +kernel) n157
def ms159 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10, 70]
theorem n159 : Done ms159 := by
  apply Done.branch 0 3 [9, 73, 137, 265, 521, 1033, 2057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876452301 (by decide +kernel) n111
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n130
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n140
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n140
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n158
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n158
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n158
def ms160 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 10]
theorem n160 : Done ms160 := by
  apply Done.branch 1 2 [6, 70, 134, 262, 518, 1030, 2054] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n112
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n159
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n159
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n159
  · exact Done.rename 0xc876ba9543210 (by decide +kernel) n159
  · exact Done.rename 0xc867ba9543210 (by decide +kernel) n159
  · exact Done.rename 0xc687ba9543210 (by decide +kernel) n159
def ms161 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 80, 160, 257, 288]
theorem n161 : Done ms161 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok161
def ms162 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 80, 160, 257, 800]
theorem n162 : Done ms162 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok162
def ms163 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 80, 160, 257]
theorem n163 : Done ms163 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n161
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n162
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n162
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n162
def ms164 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 80, 160, 289]
theorem n164 : Done ms164 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok164
def ms165 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 80, 160, 769]
theorem n165 : Done ms165 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok165
def ms166 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 80, 160]
theorem n166 : Done ms166 := by
  apply Done.branch 0 8 [257, 289, 769, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n163
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n164
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n165
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n165
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n165
def ms167 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 80, 672]
theorem n167 : Done ms167 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok167
def ms168 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 80]
theorem n168 : Done ms168 := by
  apply Done.branch 5 7 [160, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n166
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n167
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n167
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n167
def ms169 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 592, 272]
theorem n169 : Done ms169 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok169
def ms170 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 592, 274]
theorem n170 : Done ms170 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok170
def ms171 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 592, 1296]
theorem n171 : Done ms171 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok171
def ms172 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260, 592]
theorem n172 : Done ms172 := by
  apply Done.branch 4 8 [272, 274, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n169
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n170
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n171
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n171
def ms173 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 260]
theorem n173 : Done ms173 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n168
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n172
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n172
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n172
def ms174 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 772, 272]
theorem n174 : Done ms174 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok174
def ms175 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 772, 274]
theorem n175 : Done ms175 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok175
def ms176 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 772, 1296]
theorem n176 : Done ms176 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok176
def ms177 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137, 772]
theorem n177 : Done ms177 := by
  apply Done.branch 4 8 [272, 274, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n174
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n175
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n176
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n176
def ms178 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 137]
theorem n178 : Done ms178 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n173
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n177
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n177
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n177
def ms179 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 144, 257, 288]
theorem n179 : Done ms179 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok179
def ms180 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 144, 257, 800]
theorem n180 : Done ms180 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok180
def ms181 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 144, 257, 1312]
theorem n181 : Done ms181 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok181
def ms182 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 144, 257]
theorem n182 : Done ms182 := by
  apply Done.branch 5 8 [288, 800, 1312, 2336] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n179
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n180
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n181
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n181
def ms183 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 144, 289]
theorem n183 : Done ms183 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok183
def ms184 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 144, 1281]
theorem n184 : Done ms184 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok184
def ms185 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 144]
theorem n185 : Done ms185 := by
  apply Done.branch 0 8 [257, 289, 1281, 2305] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n182
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n183
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n184
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n184
def ms186 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 146]
theorem n186 : Done ms186 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok186
def ms187 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 656]
theorem n187 : Done ms187 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok187
def ms188 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264, 1168]
theorem n188 : Done ms188 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok188
def ms189 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 264]
theorem n189 : Done ms189 := by
  apply Done.branch 4 7 [144, 146, 656, 1168, 2192] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n185
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n186
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n187
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n188
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n188
def ms190 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 1288, 2050]
theorem n190 : Done ms190 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok190
def ms191 : List Nat := [60, 4544, 7680, 4130, 4113, 4100, 4104, 3, 5, 74, 6, 521, 129, 1288, 2066]
theorem n191 : Done ms191 := by
  exact Done.leaf (by decide +kernel) EFLWords18.ok191
end EFLPairProof18
