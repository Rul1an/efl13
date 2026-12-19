module
public import EFL13.M33Three.PairDerivation
public import EFL13.M33Three.PairProof19.Part0001
public import EFL13.M33Three.Words19.Part0001
@[expose] public section
namespace EFLPairProof19
open EFLPairDerivation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ms128 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 580, 72, 132, 260]
theorem n128 : Done ms128 := by
  apply Done.branch 0 6 [65, 1089, 2113, 4161] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n126
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n127
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n127
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n127
def ms129 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 580, 72, 132, 1284]
theorem n129 : Done ms129 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok129
def ms130 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 580, 72, 132]
theorem n130 : Done ms130 := by
  apply Done.branch 2 8 [260, 1284, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n128
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n129
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n129
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n129
def ms131 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 580, 72, 1156]
theorem n131 : Done ms131 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok131
def ms132 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 580, 72]
theorem n132 : Done ms132 := by
  apply Done.branch 2 7 [132, 1156, 2180, 4228] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n130
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n131
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n131
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n131
def ms133 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 580, 1096]
theorem n133 : Done ms133 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok133
def ms134 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49, 580]
theorem n134 : Done ms134 := by
  apply Done.branch 3 6 [72, 1096, 2120, 4168] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n132
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n133
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n133
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n133
def ms135 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9, 49]
theorem n135 : Done ms135 := by
  apply Done.branch 2 6 [68, 580, 1092, 2116, 4164] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n125
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n134
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n134
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n134
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n134
def ms136 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 9]
theorem n136 : Done ms136 := by
  apply Done.branch 0 4 [17, 49, 81, 145, 273, 529, 1041, 2065, 4113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n109
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n135
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n135
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n135
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n135
  · exact Done.rename 0x8765cba943210 (by decide +kernel) n135
  · exact Done.rename 0x8756cba943210 (by decide +kernel) n135
  · exact Done.rename 0x8576cba943210 (by decide +kernel) n135
  · exact Done.rename 0x5876cba943210 (by decide +kernel) n135
def ms137 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 81, 132, 260, 136]
theorem n137 : Done ms137 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok137
def ms138 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 81, 132, 260, 648]
theorem n138 : Done ms138 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok138
def ms139 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 81, 132, 260]
theorem n139 : Done ms139 := by
  apply Done.branch 3 7 [136, 648, 1160, 2184, 4232] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n137
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n138
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n138
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n138
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n138
def ms140 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 81, 132, 772]
theorem n140 : Done ms140 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok140
def ms141 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 81, 132]
theorem n141 : Done ms141 := by
  apply Done.branch 2 8 [260, 772, 1284, 2308, 4356] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n139
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n140
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n140
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n140
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n140
def ms142 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 81, 644]
theorem n142 : Done ms142 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok142
def ms143 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 81]
theorem n143 : Done ms143 := by
  apply Done.branch 2 7 [132, 644, 1156, 2180, 4228] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n141
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n142
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n142
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n142
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n142
def ms144 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 529, 80, 129, 272, 65]
theorem n144 : Done ms144 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok144
def ms145 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 529, 80, 129, 272, 1089]
theorem n145 : Done ms145 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok145
def ms146 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 529, 80, 129, 272]
theorem n146 : Done ms146 := by
  apply Done.branch 0 6 [65, 1089, 2113, 4161] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n144
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n145
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n145
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n145
def ms147 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 529, 80, 129, 1296]
theorem n147 : Done ms147 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok147
def ms148 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 529, 80, 129]
theorem n148 : Done ms148 := by
  apply Done.branch 4 8 [272, 1296, 2320, 4368] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n146
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n147
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n147
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n147
def ms149 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 529, 80, 1153]
theorem n149 : Done ms149 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok149
def ms150 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 529, 80]
theorem n150 : Done ms150 := by
  apply Done.branch 0 7 [129, 1153, 2177, 4225] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n148
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n149
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n149
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n149
def ms151 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 529, 1104]
theorem n151 : Done ms151 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok151
def ms152 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41, 529]
theorem n152 : Done ms152 := by
  apply Done.branch 4 6 [80, 1104, 2128, 4176] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n150
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n151
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n151
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n151
def ms153 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5, 41]
theorem n153 : Done ms153 := by
  apply Done.branch 0 4 [17, 81, 145, 273, 529, 1041, 2065, 4113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n135
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n143
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n143
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n143
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n152
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n152
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n152
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n152
def ms154 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 5]
theorem n154 : Done ms154 := by
  apply Done.branch 0 3 [9, 41, 73, 137, 265, 521, 1033, 2057, 4105] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n136
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n153
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n153
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n153
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n153
  · exact Done.rename 0x8765cba943210 (by decide +kernel) n153
  · exact Done.rename 0x8756cba943210 (by decide +kernel) n153
  · exact Done.rename 0x8576cba943210 (by decide +kernel) n153
  · exact Done.rename 0x5876cba943210 (by decide +kernel) n153
def ms155 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 37, 73, 145]
theorem n155 : Done ms155 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok155
def ms156 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 37, 73, 529, 144]
theorem n156 : Done ms156 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok156
def ms157 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 37, 73, 529, 1168]
theorem n157 : Done ms157 := by
  exact Done.leaf (by decide +kernel) EFLWords19.ok157
def ms158 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 37, 73, 529]
theorem n158 : Done ms158 := by
  apply Done.branch 4 7 [144, 1168, 2192, 4240] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n156
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n157
  · exact Done.rename 0xcab9876543210 (by decide +kernel) n157
  · exact Done.rename 0xacb9876543210 (by decide +kernel) n157
def ms159 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 37, 73]
theorem n159 : Done ms159 := by
  apply Done.branch 0 4 [17, 145, 273, 529, 1041, 2065, 4113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n143
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n155
  · exact Done.rename 0xcba9786543210 (by decide +kernel) n155
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n158
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n158
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n158
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n158
def ms160 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 37, 521]
theorem n160 : Done ms160 := by
  apply Done.branch 0 4 [17, 81, 145, 273, 1041, 2065, 4113] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876524310 (by decide +kernel) n152
  · exact Done.rename 0xcba9876534210 (by decide +kernel) n158
  · exact Done.rename 0xcba9867534210 (by decide +kernel) n158
  · exact Done.rename 0xcba9687534210 (by decide +kernel) n158
  · exact Done.rename 0x8765cba932410 (by decide +kernel) n158
  · exact Done.rename 0x8675cba932410 (by decide +kernel) n158
  · exact Done.rename 0x6875cba932410 (by decide +kernel) n158
def ms161 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098, 37]
theorem n161 : Done ms161 := by
  apply Done.branch 0 3 [9, 73, 137, 265, 521, 1033, 2057, 4105] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876542310 (by decide +kernel) n153
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n159
  · exact Done.rename 0xcba9867543210 (by decide +kernel) n159
  · exact Done.rename 0xcba9687543210 (by decide +kernel) n159
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n160
  · exact Done.rename 0xcb9a876543210 (by decide +kernel) n160
  · exact Done.rename 0xc9ba876543210 (by decide +kernel) n160
  · exact Done.rename 0x9cba876543210 (by decide +kernel) n160
def ms162 : List Nat := [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098]
theorem n162 : Done ms162 := by
  apply Done.branch 0 2 [5, 37, 69, 133, 261, 517, 1029, 2053, 4101] (by decide +kernel)
  intro m hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n154
  · exact Done.rename 0xcba9876543210 (by decide +kernel) n161
  · exact Done.rename 0xcba9875643210 (by decide +kernel) n161
  · exact Done.rename 0xcba9857643210 (by decide +kernel) n161
  · exact Done.rename 0xcba9587643210 (by decide +kernel) n161
  · exact Done.rename 0x8765cba943210 (by decide +kernel) n161
  · exact Done.rename 0x8756cba943210 (by decide +kernel) n161
  · exact Done.rename 0x8576cba943210 (by decide +kernel) n161
  · exact Done.rename 0x5876cba943210 (by decide +kernel) n161
end EFLPairProof19
