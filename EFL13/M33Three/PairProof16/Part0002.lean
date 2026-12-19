module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof16.Part0001
public import EFL13.M33Three.Words16.Part0001
@[expose] public section
namespace EFLPairProof16
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms128 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 770, 1025]
theorem n128 : Done ms128 := by
  apply Done.branch 7 11 [2176, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n126
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n127
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n127
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n127
def ms129 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 770, 1033]
theorem n129 : Done ms129 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok129
def ms130 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133, 770]
theorem n130 : Done ms130 := by
  apply Done.branch 0 10 [1025, 1033, 1041, 1057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n128
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n129
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n129
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n129
def ms131 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 133]
theorem n131 : Done ms131 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n89
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n114
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n123
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n123
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n123
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n130
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n130
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n130
def ms132 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 770, 1088, 2049]
theorem n132 : Done ms132 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok132
def ms133 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 770, 1088, 2053]
theorem n133 : Done ms133 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok133
def ms134 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 770, 1088]
theorem n134 : Done ms134 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n132
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n133
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n133
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n133
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n133
def ms135 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 770, 1092]
theorem n135 : Done ms135 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok135
def ms136 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 770]
theorem n136 : Done ms136 := by
  apply Done.branch 6 10 [1088, 1092, 1096, 1104, 1120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n134
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n135
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n135
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n135
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n135
def ms137 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 1282, 2112, 2049]
theorem n137 : Done ms137 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok137
def ms138 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 1282, 2112, 2053]
theorem n138 : Done ms138 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok138
def ms139 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 1282, 2112]
theorem n139 : Done ms139 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n137
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n138
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n138
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n138
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n138
def ms140 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 1282, 2116]
theorem n140 : Done ms140 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok140
def ms141 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641, 1282]
theorem n141 : Done ms141 := by
  apply Done.branch 6 11 [2112, 2116, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n139
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n140
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n140
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n140
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n140
def ms142 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66, 641]
theorem n142 : Done ms142 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n102
  · exact Done.rename 0xcba9786543201 (by decide +kernel) n130
  · exact Done.rename 0xcba9786542301 (by decide +kernel) n130
  · exact Done.rename 0xcba9786524301 (by decide +kernel) n130
  · exact Done.rename 0xcba9786254301 (by decide +kernel) n130
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n136
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n141
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n141
def ms143 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 66]
theorem n143 : Done ms143 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n103
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n131
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n131
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n131
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n131
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n142
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n142
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n142
def ms144 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 129, 17, 160, 33, 80]
theorem n144 : Done ms144 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok144
def ms145 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 129, 17, 160, 33, 592]
theorem n145 : Done ms145 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok145
def ms146 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 129, 17, 160, 33]
theorem n146 : Done ms146 := by
  apply Done.branch 4 6 [80, 592, 1104, 2128] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n144
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n145
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n145
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n145
def ms147 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 129, 17, 160, 545]
theorem n147 : Done ms147 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok147
def ms148 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 129, 17, 160]
theorem n148 : Done ms148 := by
  apply Done.branch 0 5 [33, 545, 1057, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n146
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n147
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n147
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n147
def ms149 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 129, 17, 672]
theorem n149 : Done ms149 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok149
def ms150 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 129, 17]
theorem n150 : Done ms150 := by
  apply Done.branch 5 7 [160, 672, 1184, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n148
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n149
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n149
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n149
def ms151 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 129, 529]
theorem n151 : Done ms151 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok151
def ms152 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 129]
theorem n152 : Done ms152 := by
  apply Done.branch 0 4 [17, 529, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n150
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n151
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n151
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n151
def ms153 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 133, 17, 96]
theorem n153 : Done ms153 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok153
def ms154 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 133, 17, 608]
theorem n154 : Done ms154 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok154
def ms155 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 133, 17]
theorem n155 : Done ms155 := by
  apply Done.branch 5 6 [96, 608, 1120, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n153
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n154
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n154
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n154
def ms156 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 133, 529]
theorem n156 : Done ms156 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok156
def ms157 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 133]
theorem n157 : Done ms157 := by
  apply Done.branch 0 4 [17, 529, 1041, 2065] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n155
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n156
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n156
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n156
def ms158 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 145]
theorem n158 : Done ms158 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok158
def ms159 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266, 641]
theorem n159 : Done ms159 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok159
def ms160 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 266]
theorem n160 : Done ms160 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n152
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n157
  · exact Done.rename 0xcba9678542310 (by decide +kernel) n157
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n158
  · exact Done.rename 0xcba9876453210 (by decide +kernel) n158
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n159
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n159
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n159
def ms161 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 129, 1088, 2050, 2112, 1026]
theorem n161 : Done ms161 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok161
def ms162 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 129, 1088, 2050, 2112, 1034]
theorem n162 : Done ms162 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok162
def ms163 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 129, 1088, 2050, 2112]
theorem n163 : Done ms163 := by
  apply Done.branch 1 10 [1026, 1034, 1042, 1058] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n161
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n162
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n162
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n162
def ms164 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 129, 1088, 2050, 2120]
theorem n164 : Done ms164 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok164
def ms165 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 129, 1088, 2050]
theorem n165 : Done ms165 := by
  apply Done.branch 6 11 [2112, 2120, 2128, 2144] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n163
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n164
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n164
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n164
def ms166 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 129, 1088, 2058]
theorem n166 : Done ms166 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok166
def ms167 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 129, 1088]
theorem n167 : Done ms167 := by
  apply Done.branch 1 11 [2050, 2058, 2066, 2082] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n165
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n166
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n166
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n166
def ms168 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 129, 1096]
theorem n168 : Done ms168 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok168
def ms169 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 129]
theorem n169 : Done ms169 := by
  apply Done.branch 6 10 [1088, 1096, 1104, 1120] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n167
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n168
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n168
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n168
def ms170 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 133, 1025]
theorem n170 : Done ms170 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok170
def ms171 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 133, 1033]
theorem n171 : Done ms171 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok171
def ms172 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 133]
theorem n172 : Done ms172 := by
  apply Done.branch 0 10 [1025, 1033, 1041, 1057] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n170
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n171
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n171
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n171
def ms173 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 137, 272]
theorem n173 : Done ms173 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok173
def ms174 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 137, 1296]
theorem n174 : Done ms174 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok174
def ms175 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 137]
theorem n175 : Done ms175 := by
  apply Done.branch 4 8 [272, 1296, 2320] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n173
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n174
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n174
def ms176 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 641]
theorem n176 : Done ms176 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok176
def ms177 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770, 1153]
theorem n177 : Done ms177 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok177
def ms178 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70, 770]
theorem n178 : Done ms178 := by
  apply Done.branch 0 7 [129, 133, 137, 145, 161, 641, 1153, 2177] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n169
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n172
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n175
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n175
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n175
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n176
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n177
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n177
def ms179 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 70]
theorem n179 : Done ms179 := by
  apply Done.branch 1 8 [258, 266, 274, 290, 770, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9687543201 (by decide +kernel) n131
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n160
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n160
  · exact Done.rename 0xcba9876354210 (by decide +kernel) n160
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n178
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n178
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n178
def ms180 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 129, 1282, 2049, 2176]
theorem n180 : Done ms180 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok180
def ms181 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 129, 1282, 2049, 2180]
theorem n181 : Done ms181 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok181
def ms182 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 129, 1282, 2049]
theorem n182 : Done ms182 := by
  apply Done.branch 7 11 [2176, 2180, 2184, 2192, 2208] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n180
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n181
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n181
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n181
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n181
def ms183 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 129, 1282, 2053]
theorem n183 : Done ms183 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok183
def ms184 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 129, 1282]
theorem n184 : Done ms184 := by
  apply Done.branch 0 11 [2049, 2053, 2057, 2065, 2081] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n182
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n183
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n183
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n183
  · exact Done.rename 0xcba9876254310 (by decide +kernel) n183
def ms185 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 129]
theorem n185 : Done ms185 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9768543210 (by decide +kernel) n102
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n169
  · exact Done.rename 0xcba9678542310 (by decide +kernel) n169
  · exact Done.rename 0xcba9678524310 (by decide +kernel) n169
  · exact Done.rename 0xcba9678254310 (by decide +kernel) n169
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n184
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n184
def ms186 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 133, 1282]
theorem n186 : Done ms186 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok186
def ms187 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 133]
theorem n187 : Done ms187 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n130
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n172
  · exact Done.rename 0xcba9678542310 (by decide +kernel) n175
  · exact Done.rename 0xcba9678524310 (by decide +kernel) n175
  · exact Done.rename 0xcba9678254310 (by decide +kernel) n175
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n186
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n186
def ms188 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 641, 1282]
theorem n188 : Done ms188 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok188
def ms189 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 641]
theorem n189 : Done ms189 := by
  apply Done.branch 1 8 [258, 262, 266, 274, 290, 1282, 2306] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n136
  · exact Done.rename 0xcba9678543210 (by decide +kernel) n176
  · exact Done.rename 0xcba9678542310 (by decide +kernel) n176
  · exact Done.rename 0xcba9678524310 (by decide +kernel) n176
  · exact Done.rename 0xcba9678254310 (by decide +kernel) n176
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n188
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n188
def ms190 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 1153, 2304, 2050, 1280]
theorem n190 : Done ms190 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok190
def ms191 : List Nat := [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128, 65, 130, 257, 578, 1153, 2304, 2050, 1282]
theorem n191 : Done ms191 := by
  exact Done.leaf (by decide +kernel) EFLWords16.ok191
end EFLPairProof16
