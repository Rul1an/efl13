module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data12
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def act12Y : List Nat := [99, 660, 1192, 2352, 4544, 7680, 6, 10, 17, 18, 24, 36, 68, 72, 80, 129, 130, 258, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 26, 88, 269, 522, 584, 770, 1030, 1041, 1042, 1092, 1104, 1282, 2054, 2058, 2116, 2120, 2177, 2178, 4102, 4106, 4113, 4114, 4120, 4122, 4132]
private def tree12Y : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 24], [80, 130, 544, 269, 1104, 2178], [1192, 513, 2112, 4098, 4102, 4114], [2352, 6, 520, 4097, 584, 1030], [4544, 18, 2052, 26, 1042], [129, 768, 1028, 4104, 1092, 2177, 4106, 4120, 4122], [660, 1026, 2056, 4128, 1282, 2120], [72, 514, 1025, 2176, 4100, 88, 770, 4132], [17, 576, 1280, 2050, 2054, 2058, 4113], [10, 68, 1040, 522, 1041, 2116], [36, 258, 1088, 2049, 4112], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12Y : fastAccepted act12Y tree12Y = true := by decide +kernel
private theorem paint12Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12Y) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12Y act12Y cover pass12Y

private def act12N : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 25, 26, 76, 88, 261, 262, 265, 266, 268, 270, 521, 522, 584, 769, 770, 776, 777, 778, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2061, 2062, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4109, 4110, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 9, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 88, 270, 521, 584, 769, 1029, 1041, 1042, 1092, 1104, 1281, 2053, 2057, 2116, 2120, 2177, 2178, 4101, 4105, 4113, 4114, 4120, 4121, 4132]
private def tree12NY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 24], [80, 129, 544, 270, 1104, 2177], [1192, 514, 2112, 4097, 4101, 4113], [2352, 5, 520, 4098, 584, 1029], [4544, 17, 2052, 25, 1041], [130, 768, 1028, 4104, 1092, 2178, 4105, 4120, 4121], [660, 1025, 2056, 4128, 1281, 2120], [72, 513, 1026, 2176, 4100, 88, 769, 4132], [18, 576, 1280, 2049, 2053, 2057, 4114], [9, 68, 1040, 521, 1042, 2116], [36, 257, 1088, 2050, 4112], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NY : fastAccepted act12NY tree12NY = true := by decide +kernel
private theorem paint12NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NY act12NY cover pass12NY

private def act12NN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 777, 778, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2061, 2062, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4109, 4110, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 6, 10, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4098, 4112, 4128, 26, 88, 262, 266, 522, 584, 769, 770, 776, 778, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1286, 2054, 2058, 2116, 2120, 2177, 2178, 4109, 4114]
private def tree12NNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 24, 260], [2352, 68, 514, 1025, 522], [1192, 257, 2052, 4098, 769, 2116, 4114], [4544, 18, 36, 513, 26, 1042], [6, 72, 129, 4128, 88, 262, 584, 1030, 1286, 2054], [768, 1088, 2050, 1104, 2178, 4109], [660, 1026, 2056, 1282, 2120], [17, 258, 2176, 266, 770, 778, 1041], [10, 576, 1280, 4112, 1281, 1284, 2058], [80, 520, 1028, 2049, 776, 2177], [130, 264, 544, 1040, 2112], [1092], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNY : fastAccepted act12NNY tree12NNY = true := by decide +kernel
private theorem paint12NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNY act12NNY cover pass12NNY

private def act12NNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 777, 778, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2061, 2062, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4110, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 9, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4112, 4128, 25, 88, 261, 265, 521, 584, 769, 770, 776, 777, 1029, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 2053, 2057, 2116, 2120, 2177, 2178, 4110, 4113]
private def tree12NNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 24, 260], [2352, 68, 513, 1026, 521], [1192, 258, 2052, 4097, 770, 2116, 4113], [4544, 17, 36, 514, 25, 1041], [5, 72, 130, 4128, 88, 261, 584, 1029, 1285, 2053], [768, 1088, 2049, 1104, 2177, 4110], [660, 1025, 2056, 1281, 2120], [18, 257, 2176, 265, 769, 777, 1042], [9, 576, 1280, 4112, 1282, 1284, 2057], [80, 520, 1028, 2050, 776, 2178], [129, 264, 544, 1040, 2112], [1092], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNY : fastAccepted act12NNNY tree12NNNY = true := by decide +kernel
private theorem paint12NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNY act12NNNY cover pass12NNNY

private def act12NNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 777, 778, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2061, 2062, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 6, 10, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2050, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 26, 88, 262, 266, 522, 584, 769, 770, 776, 778, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1286, 2061, 2178, 4102, 4106, 4113, 4114, 4120, 4122, 4132]
private def tree12NNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 660, 264], [4544, 544, 1026, 1042, 2061], [1192, 68, 514, 4112, 770, 4113], [2352, 10, 1025, 4100, 522], [80, 258, 2176, 4097, 262, 266, 778, 1282, 1286], [513, 2112, 4098, 769, 4102, 4106, 4114, 4122], [36, 130, 520, 1040, 776, 1041, 1104, 2178, 4132], [7680, 18, 129, 260, 26], [6, 72, 257, 4128, 88, 584, 1030], [24, 576, 1280, 2050, 1281, 1284, 4120], [17, 768, 1028, 4104, 1092], [1088], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNY : fastAccepted act12NNNNY tree12NNNNY = true := by decide +kernel
private theorem paint12NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNY act12NNNNY cover pass12NNNNY

private def act12NNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 777, 778, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2062, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 9, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 88, 261, 265, 521, 584, 769, 770, 776, 777, 1029, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 2062, 2177, 4101, 4105, 4113, 4114, 4120, 4121, 4132]
private def tree12NNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 660, 264], [4544, 544, 1025, 1041, 2062], [1192, 68, 513, 4112, 769, 4114], [2352, 9, 1026, 4100, 521], [80, 257, 2176, 4098, 261, 265, 777, 1281, 1285], [514, 2112, 4097, 770, 4101, 4105, 4113, 4121], [36, 129, 520, 1040, 776, 1042, 1104, 2177, 4132], [7680, 17, 130, 260, 25], [5, 72, 258, 4128, 88, 584, 1029], [24, 576, 1280, 2049, 1282, 1284, 4120], [18, 768, 1028, 4104, 1092], [1088], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNY : fastAccepted act12NNNNNY tree12NNNNNY = true := by decide +kernel
private theorem paint12NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNY act12NNNNNY cover pass12NNNNNY

private def act12NNNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 777, 778, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNNNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 6, 10, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 26, 88, 262, 266, 522, 584, 769, 770, 776, 778, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1286, 2054, 2058, 2116, 2120, 2177, 2178, 4102, 4106, 4113, 4114, 4120, 4122, 4132]
private def tree12NNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 24, 260], [2352, 576, 1026, 13], [4544, 36, 514, 1040, 2049, 522], [1192, 768, 2052, 4097, 770, 2116, 4113], [129, 258, 520, 4112, 262, 584, 778, 1282, 1286, 2177], [18, 68, 257, 2176, 26, 769, 1042, 4114, 4122], [80, 264, 2050, 4100, 776, 1104, 2178, 4132], [660, 10, 1088, 266, 2058, 4106], [6, 513, 4104, 1030, 2054, 4120], [17, 130, 1028, 2056, 4128, 1092, 1284], [72, 544, 1280, 4098, 88, 1281, 2120, 4102], [1025, 2112, 1041], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNNY : fastAccepted act12NNNNNNY tree12NNNNNNY = true := by decide +kernel
private theorem paint12NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNNY act12NNNNNNY cover pass12NNNNNNY

private def act12NNNNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 14, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 777, 778, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNNNNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 260, 513, 544, 576, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 76, 88, 261, 778, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1284, 1285, 2053, 2054, 2057, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4108, 4113, 4114, 4120, 4121, 4132]
private def tree12NNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 660, 1280, 4104], [1192, 6, 17, 576, 2054, 4102], [2352, 1028, 1029, 1030, 1092], [4544, 18, 544, 2056, 1042, 2057, 2060], [1040, 2049, 4100, 778, 1104, 2177, 4132], [5, 24, 130, 88, 261, 1285, 2053, 4101], [12, 1025, 76, 1041, 1281, 2124, 4108], [1026, 2052, 4097, 2116, 4105, 4113, 4121], [7680, 9, 68, 25], [129, 260, 2112, 4098, 1284, 2120, 4114], [36, 257, 1088, 2050, 4112, 2178, 4120], [72, 513, 2176, 4128], [80]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNNNY : fastAccepted act12NNNNNNNY tree12NNNNNNNY = true := by decide +kernel
private theorem paint12NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNNNY act12NNNNNNNY cover pass12NNNNNNNY

private def act12NNNNNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 14, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 777, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNNNNNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 9, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 14, 25, 88, 261, 265, 521, 584, 769, 770, 776, 777, 1029, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 2053, 2057, 2116, 2120, 2177, 2178, 4101, 4105, 4113, 4114, 4120, 4121, 4132]
private def tree12NNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 24, 260], [2352, 576, 1025, 14], [4544, 36, 513, 1040, 2050, 521], [1192, 768, 2052, 4098, 769, 2116, 4114], [130, 257, 520, 4112, 261, 584, 777, 1281, 1285, 2178], [17, 68, 258, 2176, 25, 770, 1041, 4113, 4121], [80, 264, 2049, 4100, 776, 1104, 2177, 4132], [660, 9, 1088, 265, 2057, 4105], [5, 514, 4104, 1029, 2053, 4120], [18, 129, 1028, 2056, 4128, 1092, 1284], [72, 544, 1280, 4097, 88, 1282, 2120, 4101], [1026, 2112, 1042], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNNNNY : fastAccepted act12NNNNNNNNY tree12NNNNNNNNY = true := by decide +kernel
private theorem paint12NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNNNNY act12NNNNNNNNY cover pass12NNNNNNNNY

private def act12NNNNNNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 777, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNNNNNNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 258, 260, 514, 544, 576, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 26, 76, 88, 262, 777, 1029, 1030, 1041, 1042, 1092, 1104, 1282, 1284, 1286, 2053, 2054, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4106, 4108, 4113, 4114, 4120, 4122, 4132]
private def tree12NNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 660, 1280, 4104], [1192, 5, 18, 576, 2053, 4101], [2352, 1028, 1029, 1030, 1092], [4544, 17, 544, 2056, 1041, 2058, 2060], [1040, 2050, 4100, 777, 1104, 2178, 4132], [6, 24, 129, 88, 262, 1286, 2054, 4102], [12, 1026, 76, 1042, 1282, 2124, 4108], [1025, 2052, 4098, 2116, 4106, 4114, 4122], [7680, 10, 68, 26], [130, 260, 2112, 4097, 1284, 2120, 4113], [36, 258, 1088, 2049, 4112, 2177, 4120], [72, 514, 2176, 4128], [80]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNNNNNY : fastAccepted act12NNNNNNNNNY tree12NNNNNNNNNY = true := by decide +kernel
private theorem paint12NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNNNNNY act12NNNNNNNNNY cover pass12NNNNNNNNNY

private def act12NNNNNNNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNNNNNNNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 258, 264, 513, 514, 520, 544, 576, 768, 1026, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 76, 88, 266, 521, 522, 584, 770, 776, 1042, 1104, 1285, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4132]
private def tree12NNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 264], [1192, 80, 768, 2049, 4100, 4102], [2352, 72, 1026, 4097, 76, 584], [4544, 6, 520, 1040, 521, 2054], [10, 26, 522, 1285, 2058, 4106, 4122], [129, 1088, 4128, 266, 770, 776, 1104, 2177, 4132], [12, 18, 513, 1042, 2060, 2124, 4108], [24, 36, 2050, 25, 88, 2178, 4120, 4121], [660, 2056, 4098, 2057, 2120], [9, 68, 544, 2176, 4112, 4114], [514, 2112, 4104, 2116, 4105], [17, 258, 576, 2052, 4113], [130]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNNNNNNY : fastAccepted act12NNNNNNNNNNY tree12NNNNNNNNNNY = true := by decide +kernel
private theorem paint12NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNNNNNNY act12NNNNNNNNNNY cover pass12NNNNNNNNNNY

private def act12NNNNNNNNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1286, 2053, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4132]
private def act12NNNNNNNNNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 10, 12, 18, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4098, 4100, 4128, 76, 261, 262, 266, 268, 522, 584, 769, 770, 776, 1029, 1030, 1042, 1092, 1104, 1281, 1282, 1284, 1286, 2053, 2054, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4102, 4121, 4132]
private def tree12NNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 12, 268], [2352, 6, 72, 513, 1030, 4102], [1192, 260, 576, 261, 262], [4544, 544, 1040, 2052, 2053, 2054, 2060], [1028, 2050, 1092, 1284, 2178, 4121], [68, 257, 4098, 76, 769, 1281, 2116, 2124], [258, 2112, 4128, 266, 770, 1029, 1286], [36, 80, 514, 1280, 2049, 522, 2177, 4132], [660, 10, 1025, 2058], [5, 520, 1026, 2176, 584, 1042, 1282], [18, 129, 264, 1088, 4100, 776], [130, 768, 2056, 2120], [1104]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNNNNNNNY : fastAccepted act12NNNNNNNNNNNY tree12NNNNNNNNNNNY = true := by decide +kernel
private theorem paint12NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNNNNNNNY act12NNNNNNNNNNNY cover pass12NNNNNNNNNNNY

private def act12NNNNNNNNNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 1286, 2053, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4122, 4132]
private def act12NNNNNNNNNNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 264, 513, 514, 520, 544, 576, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 76, 88, 265, 521, 522, 584, 769, 776, 1041, 1104, 1286, 2053, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4105, 4106, 4108, 4113, 4114, 4120, 4122, 4132]
private def tree12NNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 12], [1192, 514, 2112, 4097, 4101, 4113], [2352, 68, 520, 521, 522], [4544, 5, 10, 544, 26, 2053], [24, 2176, 25, 88, 1286, 4120], [80, 130, 264, 4100, 265, 776, 1104, 2178, 4132], [17, 768, 2056, 4128, 1041, 2058, 2060, 2120, 2124], [18, 513, 2052, 769, 2116, 4114, 4122], [660, 9, 1088, 2057, 4105], [576, 1040, 2049, 4104, 2177, 4106, 4108], [72, 129, 2050, 4112, 76, 584], [36, 257, 4098], [1025]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNNNNNNNNY : fastAccepted act12NNNNNNNNNNNNY tree12NNNNNNNNNNNNY = true := by decide +kernel
private theorem paint12NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNNNNNNNNY act12NNNNNNNNNNNNY cover pass12NNNNNNNNNNNNY

private def act12NNNNNNNNNNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4122, 4132]
private def act12NNNNNNNNNNNNNY : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 12, 17, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4100, 4128, 76, 261, 262, 265, 268, 521, 584, 769, 770, 776, 1029, 1030, 1041, 1092, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4122, 4132]
private def tree12NNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[99, 7680, 12, 268], [2352, 5, 72, 514, 1029, 4101], [1192, 260, 576, 261, 262], [4544, 544, 1040, 2049, 2053, 2057], [129, 1028, 1092, 1284, 2177, 4122], [68, 513, 1280, 4128, 76, 1282, 2116, 2124], [1088, 2050, 4100, 265, 521, 769, 776, 1104, 2178, 4132], [660, 257, 2056, 1281, 2120], [6, 9, 80, 768, 1030, 2054], [258, 1025, 2052, 770, 1041, 2060], [17, 36, 130, 264, 2112], [520, 1026, 2176, 4097, 584], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNNNNNNNNNY : fastAccepted act12NNNNNNNNNNNNNY tree12NNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint12NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNNNNNNNNNY act12NNNNNNNNNNNNNY cover pass12NNNNNNNNNNNNNY

private def act12NNNNNNNNNNNNNN : List Nat := [99, 660, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 17, 18, 24, 36, 68, 72, 80, 129, 130, 257, 258, 260, 264, 513, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 76, 88, 261, 262, 265, 266, 268, 521, 522, 584, 769, 770, 776, 1029, 1030, 1041, 1042, 1092, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2058, 2060, 2116, 2120, 2124, 2177, 2178, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4132]
private def tree12NNNNNNNNNNNNNN : EFLTwoFivesTwoQuads.Tree := .split 2124 (.leaf [[99, 660, 1280, 4104], [1192, 258, 4097, 770, 4101, 4113], [2352, 9, 130, 1028, 521, 4105], [4544, 5, 10, 26, 522, 1029], [514, 1025, 4128, 1041, 1281, 2124], [7680, 36, 80, 264, 265, 266], [18, 129, 768, 776, 1042, 2177, 4114], [260, 520, 2050, 4112, 261, 1284, 2178], [6, 17, 544, 1088, 2176, 25, 262, 4102], [24, 513, 1026, 4100, 1282, 4132], [257, 1040, 4098, 769, 1104, 4106], [576, 2049, 1030, 4120], []]) (.split 265 (.leaf [[99, 7680, 12], [1192, 6, 80, 513, 262, 2054, 4102], [2352, 576, 1025, 4104, 4106, 4108], [4544, 5, 10, 26, 522, 1029, 2053], [660, 1026, 2112, 4128, 265], [72, 2049, 88, 584, 1030, 1282, 1284, 2177], [768, 1040, 76, 1041, 1042, 2060, 2116, 2120], [18, 68, 520, 2176, 1092, 4114], [1280, 2050, 4100, 2058, 2178, 4101, 4132], [129, 260, 544, 1088, 2056, 4098, 1104], [17, 258, 2052, 770, 4113], [24, 36, 514, 4097], [130, 1028, 4112, 4120]]) (.split 26 (.leaf [[99, 7680, 12, 268], [4544, 544, 1025, 26, 1029], [1192, 257, 576, 2050, 4112, 261], [2352, 68, 129, 514, 76, 1092], [660, 72, 1280, 4098, 1281, 2120], [520, 1028, 2176, 4128, 584, 1284, 2177, 2178], [17, 768, 2052, 1041, 2054, 2060, 2116, 4113], [513, 1088, 4100, 769, 1104, 4102, 4108, 4132], [6, 9, 80, 262, 521, 1030, 2057, 4105], [36, 258, 2049, 4104, 770, 1282], [5, 264, 1026, 776, 2053, 4101], [130, 260, 1040, 2056, 4097], [2112]]) (.split 262 (.split 2057 (.leaf [[99, 660, 1280, 4104], [4544, 514, 1028, 2057], [1192, 5, 80, 768, 2050, 4101], [2352, 12, 513, 1026, 76, 4108], [7680, 72, 129, 88, 262], [17, 520, 2052, 522, 584, 776, 1041, 4113], [544, 1025, 2112, 4112, 1029, 1281, 4114, 4120], [10, 257, 1088, 2176, 4128, 769, 1092, 1104], [18, 264, 576, 4100, 1042, 4132], [68, 1040, 4098, 2116, 4106], [24, 36, 130, 4097, 2178], [], []]) (.leaf [[99, 660, 264], [1192, 18, 513, 2052, 769, 2116, 4114], [4544, 9, 1028, 2050, 25, 521], [2352, 12, 130, 576, 1025, 4108], [7680, 24, 129, 88, 262], [520, 1040, 2049, 4100, 776, 1042, 1104, 2177, 4132], [544, 1026, 2056, 4097, 2060, 2120, 4113], [514, 1088, 2176, 4104, 1092, 4105, 4120], [5, 10, 80, 522, 1029, 2053, 4101], [72, 257, 4128, 76, 584, 1281, 2178], [17, 68, 768, 1041, 2058, 4106], [36, 1280, 2112, 4098], [4112]])) (.split 2060 (.leaf [[99, 7680, 24, 260], [4544, 6, 9, 25, 521, 1030], [1192, 768, 2112, 4098, 769, 4102, 4114], [2352, 576, 1028, 4104, 4105, 4106], [660, 10, 1088, 2049, 4128, 266], [257, 544, 2050, 88, 261, 1281, 2178, 4120], [513, 1026, 1042, 1282, 2060], [5, 2176, 4112, 522, 770, 776, 1029], [18, 72, 129, 1280, 584, 1284, 2177], [17, 68, 258, 520, 1092, 4113], [80, 264, 514, 4100, 1104, 4101, 4132], [36, 130, 1025, 1041], [1040, 4097]]) (.split 1029 (.leaf [[99, 660, 1280, 2056], [4544, 9, 36, 514, 25, 2057], [1192, 6, 257, 576, 2054, 4102], [2352, 1088, 4104, 4105, 4106, 4108], [10, 68, 4112, 266, 522, 2058, 4113], [72, 258, 4097, 76, 88, 770, 1282, 2120], [7680, 12, 17, 130, 268], [260, 520, 1026, 2049, 4128, 584, 1042, 2177], [24, 544, 2050, 1029, 2178, 4120], [129, 264, 2052, 4098, 776, 2116, 4114], [18, 513, 2112, 4100, 521, 769, 4132], [768, 1040, 2176, 1104], [80]]) (.leaf [[99, 7680, 12, 268], [1192, 257, 2112, 4098, 769, 4102, 4114], [4544, 18, 36, 2056, 1042, 2057], [2352, 9, 68, 130, 521, 1092, 4105], [660, 10, 1088, 4097, 266, 2058], [72, 514, 1025, 4128, 76, 88, 1281, 2120], [5, 520, 1040, 261, 522, 584, 2053, 4101], [24, 258, 2052, 25, 770, 1282, 2116, 4120], [17, 264, 2050, 4100, 776, 1041, 2178, 4132], [80, 768, 2049, 4104, 1104, 2177, 4106, 4108], [260, 576, 1026, 2176, 4112, 4113], [6, 513, 1280, 2054], [129, 544, 1028, 1030, 1284]]))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass12NNNNNNNNNNNNNN : fastAccepted act12NNNNNNNNNNNNNN tree12NNNNNNNNNNNNNN = true := by decide +kernel
private theorem paint12NNNNNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNNNNNN) : Colourable 13 13 F :=
  fastAccepted_sound lin tree12NNNNNNNNNNNNNN act12NNNNNNNNNNNNNN cover pass12NNNNNNNNNNNNNN

private theorem paint12NNNNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 4122 cover
  · have h : act12NNNNNNNNNNNNN.filter (keepWith 13 4122) = act12NNNNNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNNNNNY F lin
  · have h : act12NNNNNNNNNNNNN.filter (fun y => y != 4122) = act12NNNNNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNNNNNN F lin

private theorem paint12NNNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 1286 cover
  · have h : act12NNNNNNNNNNNN.filter (keepWith 13 1286) = act12NNNNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNNNNY F lin
  · have h : act12NNNNNNNNNNNN.filter (fun y => y != 1286) = act12NNNNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNNNNN F lin

private theorem paint12NNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 4121 cover
  · have h : act12NNNNNNNNNNN.filter (keepWith 13 4121) = act12NNNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNNNY F lin
  · have h : act12NNNNNNNNNNN.filter (fun y => y != 4121) = act12NNNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNNNN F lin

private theorem paint12NNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 1285 cover
  · have h : act12NNNNNNNNNN.filter (keepWith 13 1285) = act12NNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNNY F lin
  · have h : act12NNNNNNNNNN.filter (fun y => y != 1285) = act12NNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNNN F lin

private theorem paint12NNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 777 cover
  · have h : act12NNNNNNNNN.filter (keepWith 13 777) = act12NNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNY F lin
  · have h : act12NNNNNNNNN.filter (fun y => y != 777) = act12NNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNNN F lin

private theorem paint12NNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 14 cover
  · have h : act12NNNNNNNN.filter (keepWith 13 14) = act12NNNNNNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNY F lin
  · have h : act12NNNNNNNN.filter (fun y => y != 14) = act12NNNNNNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNNNNNN F lin

private theorem paint12NNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 778 cover
  · have h : act12NNNNNNN.filter (keepWith 13 778) = act12NNNNNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNNNNY F lin
  · have h : act12NNNNNNN.filter (fun y => y != 778) = act12NNNNNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNNNNN F lin

private theorem paint12NNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 13 cover
  · have h : act12NNNNNN.filter (keepWith 13 13) = act12NNNNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNNNY F lin
  · have h : act12NNNNNN.filter (fun y => y != 13) = act12NNNNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNNNN F lin

private theorem paint12NNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 2062 cover
  · have h : act12NNNNN.filter (keepWith 13 2062) = act12NNNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNNY F lin
  · have h : act12NNNNN.filter (fun y => y != 2062) = act12NNNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNNN F lin

private theorem paint12NNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNNN) : Colourable 13 13 F := by
  apply colorSplit lin 2061 cover
  · have h : act12NNNN.filter (keepWith 13 2061) = act12NNNNY := by decide +kernel
    rw [h]
    exact paint12NNNNY F lin
  · have h : act12NNNN.filter (fun y => y != 2061) = act12NNNNN := by decide +kernel
    rw [h]
    exact paint12NNNNN F lin

private theorem paint12NNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NNN) : Colourable 13 13 F := by
  apply colorSplit lin 4110 cover
  · have h : act12NNN.filter (keepWith 13 4110) = act12NNNY := by decide +kernel
    rw [h]
    exact paint12NNNY F lin
  · have h : act12NNN.filter (fun y => y != 4110) = act12NNNN := by decide +kernel
    rw [h]
    exact paint12NNNN F lin

private theorem paint12NN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12NN) : Colourable 13 13 F := by
  apply colorSplit lin 4109 cover
  · have h : act12NN.filter (keepWith 13 4109) = act12NNY := by decide +kernel
    rw [h]
    exact paint12NNY F lin
  · have h : act12NN.filter (fun y => y != 4109) = act12NNN := by decide +kernel
    rw [h]
    exact paint12NNN F lin

private theorem paint12N (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act12N) : Colourable 13 13 F := by
  apply colorSplit lin 270 cover
  · have h : act12N.filter (keepWith 13 270) = act12NY := by decide +kernel
    rw [h]
    exact paint12NY F lin
  · have h : act12N.filter (fun y => y != 270) = act12NN := by decide +kernel
    rw [h]
    exact paint12NN F lin

private theorem paint12 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active12) : Colourable 13 13 F := by
  apply colorSplit lin 269 cover
  · have h : active12.filter (keepWith 13 269) = act12Y := by decide +kernel
    rw [h]
    exact paint12Y F lin
  · have h : active12.filter (fun y => y != 269) = act12N := by decide +kernel
    rw [h]
    exact paint12N F lin

theorem rootColor12 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active12) : Colourable 13 13 F :=
  paint12 F lin cover

end EFLSixAnchors
