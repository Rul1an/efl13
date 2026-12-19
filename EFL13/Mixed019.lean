module
public import EFL13.Tree
@[expose] public section

namespace EFLTree.Mixed019
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def mandatory : List Nat := [31, 480, 4624, 2816, 1664, 584, 548, 513, 514, 7168]
def admissible : List Nat := restrictBy 13 mandatory ([31, 480] ++ shortMasks 13)

def yesColours : Nat → Fin 13
  | 31 | 480 | 7168 => 0
  | 1088 | 2176 | 2177 | 2178 | 2180 | 2184 | 4624 => 1
  | 584 | 1028 | 2049 | 4098 | 4130 | 4226 | 4354 => 2
  | 144 | 264 | 1288 | 2192 | 4160 | 4161 | 4162 | 4164 => 3
  | 65 | 260 | 514 | 1284 | 2113 | 4104 | 4136 | 4232 => 4
  | 34 | 80 | 1664 | 2082 | 4352 | 4353 | 4356 | 4360 => 5
  | 66 | 1057 | 2816 | 4100 | 4228 => 6
  | 258 | 548 | 1032 | 2064 | 2128 | 4224 | 4225 => 7
  | 130 | 257 | 1040 | 1104 | 2052 | 4128 => 8
  | 132 | 272 | 1026 | 1090 | 2056 | 2088 | 4097 => 9
  | 48 | 68 | 136 | 513 | 1092 | 2050 => 10
  | 40 | 129 | 1280 | 1296 | 2112 | 2114 | 2116 => 11
  | 1282 | 2080 | 2096 => 12
  | _ => 0
def noColours : Nat → Fin 13
  | 31 | 480 | 7168 => 0
  | 34 | 65 | 132 | 264 | 1058 | 2113 | 4624 => 1
  | 272 | 1296 | 2052 | 2116 | 2180 | 4128 | 4129 | 4130 | 4136 => 2
  | 1032 | 1064 | 1288 | 2176 | 2192 | 4160 | 4161 | 4162 | 4164 => 3
  | 1056 | 1072 | 2112 | 4224 | 4225 | 4226 | 4228 | 4232 => 4
  | 80 | 1664 | 2128 | 4352 | 4353 | 4354 | 4356 | 4360 => 5
  | 260 | 584 | 1040 | 2049 | 2081 | 2177 | 4098 => 6
  | 258 | 548 | 1088 | 1104 | 2056 | 2184 | 4097 => 7
  | 144 | 514 | 1025 | 1089 | 1281 | 2080 | 2088 | 4100 => 8
  | 513 | 1280 | 1284 | 2050 | 2082 | 2114 | 2178 | 4104 => 9
  | 48 | 129 | 1026 | 1090 | 1282 | 2096 => 10
  | 40 | 68 | 130 | 257 | 1092 | 2064 => 11
  | 33 | 66 | 136 | 1028 | 2816 => 12
  | _ => 0
def branch : Tree 13 := .split 1057 (.leaf yesColours) (.leaf noColours)
theorem branch_accepted : check 13 admissible branch = true := by decide +kernel

theorem mixed019_positive (F : Nat → Prop) (linear : Linear 13 F)
    (mandatory_lines : ∀ a ∈ mandatory, F a)
    (sizes : ∀ a, F a → a = 31 ∨ a = 480 ∨ Short 13 a) : Colourable 13 13 F := by
  apply check_sound branch linear admissible _ branch_accepted
  intro a ha
  apply mem_restrictBy linear mandatory_lines ha
  rcases sizes a ha with rfl | rfl | h
  · simp
  · simp
  · exact List.mem_append_right _ (mem_shortMasks h)


def exactFixture (present : Bool) (lines : List Nat) : Bool :=
  lines.length == 34 && (lines.filter (fun m => overlap 13 m m == 3)).length == 15 &&
  (lines.filter (fun m => overlap 13 m m == 2)).length == 17 &&
  mandatory.all (fun m => lines.contains m) && (lines.contains 1057 == present) &&
  (List.range 13).all (fun i => (List.range 13).all (fun j => i >= j ||
    (lines.filter (fun m => m.testBit i && m.testBit j)).length == 1))

def yesFamily : List Nat := [31, 480, 4624, 2816, 1664, 584, 548, 513, 514, 7168, 1057, 2113, 4225, 2082, 1090, 4354, 4164, 2180, 1284, 257, 130, 40, 136, 264, 1032, 2056, 4104, 48, 80, 144, 272, 1040, 2064, 4128]
theorem yesFamily_exact : exactFixture true yesFamily = true := by decide +kernel
theorem yesFamily_coloured : leafOK 13 yesFamily yesColours = true := by decide +kernel
def noFamily : List Nat := [31, 480, 4624, 2816, 1664, 584, 548, 513, 514, 7168, 2081, 1089, 4225, 1058, 2114, 4354, 4164, 2180, 1284, 257, 130, 40, 136, 264, 1032, 2056, 4104, 48, 80, 144, 272, 1040, 2064, 4128]
theorem noFamily_exact : exactFixture false noFamily = true := by decide +kernel
theorem noFamily_coloured : leafOK 13 noFamily noColours = true := by decide +kernel
end EFLTree.Mixed019
