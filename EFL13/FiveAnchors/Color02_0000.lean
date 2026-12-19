module
public import EFL13.SixAnchors.ColorFast
public import EFL13.FiveAnchors.Data02
@[expose] public section

namespace EFLFiveAnchors
open EFLTree
open EFLSixAnchors
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def Color02_0000_YActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 145, 146, 271, 545, 546, 641, 642, 1041, 1042, 1089, 1090, 2113, 2114, 2120, 2177, 2178, 2180, 4113, 4114, 4120, 4129, 4130, 4132]
private def tree02Y : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 96, 144, 271], [596, 1192, 2050, 4097], [2352, 72, 640, 1028, 4098, 641], [4544, 36, 514, 1025, 2056, 1041], [18, 65, 520, 97, 146, 1089, 2113, 4114], [17, 66, 768, 98, 145, 1090, 2114, 4113], [33, 1088, 2176, 4112, 545, 2178, 2180, 4120], [130, 1040, 2112, 4128, 642, 2120, 4129, 4132], [24, 544, 1280, 2049, 4100, 546, 2177], [34, 132, 513, 4130], [129, 1026, 2052, 4104, 1042], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02Y : fastAccepted Color02_0000_YActiveInternal tree02Y = true := by decide +kernel
private theorem paint02Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_YActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02Y Color02_0000_YActiveInternal cover pass02Y


def Color02_0000_YActive : List Nat := [596, 1192, 2352, 4544, 7680, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 145, 146, 271, 545, 546, 641, 642, 1041, 1042, 1089, 1090, 2113, 2114, 2120, 2177, 2178, 2180, 4113, 4114, 4120, 4129, 4130, 4132]
theorem Color02_0000_Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_YActive) : Colourable 13 13 F :=
  paint02Y F lin cover

private def Color02_0000_NYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 145, 146, 545, 546, 641, 642, 769, 770, 776, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2063, 4113, 4114, 4120, 4129, 4130, 4132]
private def tree02NY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 544, 1040, 2063], [596, 1192, 258, 4097], [2352, 130, 1025, 4104, 642, 1089], [7680, 36, 66, 129, 264, 145], [18, 513, 2112, 146, 545, 769, 1042, 4114], [17, 72, 132, 514, 546, 770, 1041, 4113], [33, 640, 1280, 4112, 97, 1282, 1284, 4120], [144, 768, 1026, 4128, 776, 1090, 4129, 4132], [96, 257, 520, 2176, 4100, 98, 1281], [24, 34, 65, 1028, 4130], [260, 1088, 4098, 641], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NY : fastAccepted Color02_0000_NYActiveInternal tree02NY = true := by decide +kernel
private theorem paint02NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NY Color02_0000_NYActiveInternal cover pass02NY


def Color02_0000_NYActive : List Nat := [596, 1192, 2352, 4544, 7680, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 145, 146, 545, 546, 641, 642, 769, 770, 776, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2063, 4113, 4114, 4120, 4129, 4130, 4132]
theorem Color02_0000_NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NYActive) : Colourable 13 13 F :=
  paint02NY F lin cover

private def Color02_0000_NNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4112, 4128, 97, 98, 145, 146, 545, 546, 641, 642, 769, 770, 776, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4111]
private def tree02NNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2352, 640, 1088, 4111], [596, 1192, 258, 2049], [4544, 34, 1025, 2056, 546, 1041], [7680, 18, 33, 132, 264, 97], [24, 66, 513, 98, 641, 769, 1090, 2114], [36, 65, 514, 4112, 642, 770, 1089, 2113], [129, 544, 1280, 2112, 145, 1282, 1284, 2120], [96, 768, 1026, 2176, 776, 1042, 2177, 2180], [144, 257, 520, 2052, 4128, 146, 1281], [17, 72, 130, 1028, 2178], [260, 1040, 2050, 545], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNY : fastAccepted Color02_0000_NNYActiveInternal tree02NNY = true := by decide +kernel
private theorem paint02NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNY Color02_0000_NNYActiveInternal cover pass02NNY


def Color02_0000_NNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4112, 4128, 97, 98, 145, 146, 545, 546, 641, 642, 769, 770, 776, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4111]
theorem Color02_0000_NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNYActive) : Colourable 13 13 F :=
  paint02NNY F lin cover

private def Color02_0000_NNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 15, 97, 98, 145, 146, 545, 546, 641, 642, 769, 770, 776, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4113, 4114, 4120, 4129, 4130, 4132]
private def tree02NNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2352, 640, 1088, 15], [596, 257, 2176, 4098, 1281, 4130], [65, 130, 264, 4100, 97, 146, 642, 1089, 2178], [7680, 17, 96, 258, 145], [18, 513, 2056, 545, 641, 769, 1042, 2120, 4114], [4544, 544, 1025, 2050, 1041], [1192, 260, 2112, 4097, 2114, 4113], [34, 129, 1280, 4104, 98, 546, 1284, 2177, 4120], [33, 72, 132, 514, 1040, 770, 2180, 4129], [36, 144, 520, 1026, 2049, 1282, 2113, 4132], [66, 768, 2052, 4112, 776, 1090], [24, 1028, 4128], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNY : fastAccepted Color02_0000_NNNYActiveInternal tree02NNNY = true := by decide +kernel
private theorem paint02NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNY Color02_0000_NNNYActiveInternal cover pass02NNNY


def Color02_0000_NNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 15, 97, 98, 145, 146, 545, 546, 641, 642, 769, 770, 776, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4113, 4114, 4120, 4129, 4130, 4132]
theorem Color02_0000_NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNYActive) : Colourable 13 13 F :=
  paint02NNNY F lin cover

private def Color02_0000_NNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 260, 544, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 779, 1029, 1030, 1041, 1042, 1089, 1090, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
private def tree02NNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[132, 1040, 2112, 4128, 779], [596, 1192, 2050, 4097], [7680, 12, 33, 130, 97, 146], [2352, 5, 72, 4098, 133, 1029], [4544, 6, 17, 38, 1030, 2054], [24, 96, 1280, 134, 2178, 2180, 2181, 2182, 4120], [144, 2056, 37, 2120, 4101, 4129, 4132, 4133, 4134], [66, 1028, 98, 145, 1284, 2114, 4113], [18, 640, 2049, 1042, 2053, 2113, 4114], [34, 1025, 2052, 1041, 1089, 2060, 4130], [36, 129, 1026, 4104, 1090, 2177], [65, 544, 2176, 4100, 4102, 4108], [260, 1088, 4112]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNY : fastAccepted Color02_0000_NNNNYActiveInternal tree02NNNNY = true := by decide +kernel
private theorem paint02NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNY Color02_0000_NNNNYActiveInternal cover pass02NNNNY


def Color02_0000_NNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 260, 544, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 779, 1029, 1030, 1041, 1042, 1089, 1090, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
theorem Color02_0000_NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNYActive) : Colourable 13 13 F :=
  paint02NNNNY F lin cover

private def Color02_0000_NNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 264, 513, 514, 520, 544, 640, 768, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 521, 522, 545, 546, 641, 642, 776, 1287, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
private def tree02NNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[72, 544, 2176, 4112, 1287], [596, 1192, 2050, 4097], [7680, 12, 17, 66, 98, 145], [2352, 9, 132, 4098, 73, 521], [4544, 10, 33, 26, 522, 2058], [36, 144, 768, 74, 2114, 2120, 2121, 2122, 4132], [96, 2052, 25, 2180, 4105, 4113, 4120, 4121, 4122], [130, 520, 97, 146, 776, 2178, 4129], [34, 1088, 2049, 546, 2057, 2177, 4130], [18, 513, 2056, 545, 641, 2060, 4114], [24, 65, 514, 4100, 642, 2113], [129, 1040, 2112, 4104, 4106, 4108], [264, 640, 4128]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNY : fastAccepted Color02_0000_NNNNNYActiveInternal tree02NNNNNY = true := by decide +kernel
private theorem paint02NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNY Color02_0000_NNNNNYActiveInternal cover pass02NNNNNY


def Color02_0000_NNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 264, 513, 514, 520, 544, 640, 768, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 521, 522, 545, 546, 641, 642, 776, 1287, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
theorem Color02_0000_NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNY F lin cover

private def Color02_0000_NNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2052, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1281, 1282, 1284, 1285, 1286, 2123, 2180, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
private def tree02NNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[144, 768, 1028, 4128, 2123], [596, 1192, 258, 4097], [4544, 12, 33, 1026, 545, 1042], [2352, 5, 520, 4098, 133, 1029], [7680, 6, 17, 38, 134, 262], [24, 544, 2176, 1030, 1282, 1284, 1285, 1286, 4120], [264, 1040, 37, 776, 4101, 4129, 4132, 4133, 4134], [132, 514, 546, 770, 1041, 2180, 4113], [18, 257, 1088, 146, 261, 769, 4114], [34, 129, 260, 145, 268, 641, 4130], [36, 130, 1025, 4104, 642, 1281], [96, 513, 1280, 4100, 4102, 4108], [640, 2052, 4112]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNY : fastAccepted Color02_0000_NNNNNNYActiveInternal tree02NNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNY Color02_0000_NNNNNNYActiveInternal cover pass02NNNNNNY


def Color02_0000_NNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2052, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1281, 1282, 1284, 1285, 1286, 2123, 2180, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
theorem Color02_0000_NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNY F lin cover

private def Color02_0000_NNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 265, 266, 268, 521, 522, 545, 546, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2120, 2183, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
private def tree02NNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[96, 520, 1280, 4112, 2183], [596, 1192, 258, 4097], [4544, 12, 544, 1025, 546, 1041], [2352, 9, 1026, 73, 521, 4105], [7680, 10, 36, 26, 74, 266], [1040, 2112, 4128, 522, 770, 776, 777, 778, 4132], [768, 1088, 4104, 4106, 4108, 4120, 4121, 4122], [33, 72, 545, 1042, 1282, 2120, 4129], [257, 4098, 265, 769, 1281, 4114, 4130], [18, 65, 264, 640, 97, 268, 1089], [24, 66, 260, 513, 98, 1090], [17, 34, 1028, 25, 1284, 4113], [144, 514, 2056, 4100]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNY : fastAccepted Color02_0000_NNNNNNNYActiveInternal tree02NNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNY Color02_0000_NNNNNNNYActiveInternal cover pass02NNNNNNNY


def Color02_0000_NNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 265, 266, 268, 521, 522, 545, 546, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2120, 2183, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
theorem Color02_0000_NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4128, 37, 38, 97, 98, 133, 134, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4123, 4132]
private def tree02NNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[96, 768, 1028, 2176, 4123], [596, 1192, 258, 2049], [2352, 12, 129, 1026, 641, 1090], [4544, 5, 520, 2050, 37, 1029], [7680, 6, 65, 38, 134, 262], [144, 544, 2112, 1030, 1282, 1284, 1285, 1286, 2120], [264, 1088, 4128, 133, 776, 2053, 2177, 2180, 2181, 2182], [36, 514, 642, 770, 1089, 2113, 4132], [66, 257, 1040, 98, 261, 769, 2114], [33, 130, 260, 97, 268, 545, 2178], [34, 72, 132, 1025, 546, 1281], [513, 1280, 2052, 2054, 2060], [640, 2056, 4100]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNYActiveInternal tree02NNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNY Color02_0000_NNNNNNNNYActiveInternal cover pass02NNNNNNNNY


def Color02_0000_NNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4128, 37, 38, 97, 98, 133, 134, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4123, 4132]
theorem Color02_0000_NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4104, 4112, 25, 26, 73, 74, 145, 146, 265, 266, 268, 521, 522, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4120, 4135]
private def tree02NNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[144, 520, 1280, 2112, 4135], [596, 1192, 258, 2049], [2352, 12, 640, 1025, 642, 1089], [4544, 9, 1026, 25, 521, 2057], [7680, 10, 132, 26, 74, 266], [1088, 2176, 4112, 522, 770, 776, 777, 778, 2180], [768, 1040, 2056, 2058, 2060, 2120, 2121, 2122], [24, 129, 641, 1090, 1282, 2177, 4120], [257, 2050, 265, 769, 1281, 2114, 2178], [17, 66, 264, 544, 145, 268, 1041], [18, 72, 260, 513, 146, 1042], [65, 130, 1028, 73, 1284, 2113], [96, 514, 2052, 4104]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNYActiveInternal tree02NNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNY Color02_0000_NNNNNNNNNYActiveInternal cover pass02NNNNNNNNNY


def Color02_0000_NNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4104, 4112, 25, 26, 73, 74, 145, 146, 265, 266, 268, 521, 522, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4120, 4135]
theorem Color02_0000_NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 263, 521, 522, 545, 546, 641, 642, 776, 1041, 1042, 1089, 1090, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
private def tree02NNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 24, 96, 263], [596, 1192, 2049, 4098], [2352, 10, 132, 1025, 522, 1089, 4106], [4544, 9, 36, 1026, 25, 521, 2057], [72, 144, 768, 4100, 73, 74, 2120, 2121, 2122, 4132], [544, 1088, 2176, 26, 2177, 2180, 4114, 4120, 4122], [17, 34, 520, 2052, 98, 145, 776, 1041, 4130], [12, 33, 130, 1280, 97, 146, 642, 2178, 4129], [66, 640, 4104, 1090, 2114, 4105, 4108, 4121], [129, 1040, 2056, 4128, 641, 2058, 2060], [264, 514, 1028, 2112, 4097, 546, 4113], [18, 65, 1042, 2113], [513, 2050, 4112, 545]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNYActiveInternal tree02NNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNY Color02_0000_NNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNY


def Color02_0000_NNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 263, 521, 522, 545, 546, 641, 642, 776, 1041, 1042, 1089, 1090, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
theorem Color02_0000_NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 260, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 267, 545, 546, 641, 642, 1029, 1030, 1041, 1042, 1089, 1090, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
private def tree02NNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 36, 144, 267], [596, 1192, 2049, 4098], [2352, 6, 72, 513, 641, 1030, 4102], [4544, 5, 24, 514, 37, 1029, 2053], [96, 132, 1280, 4104, 133, 134, 2180, 2181, 2182, 4120], [640, 1040, 2112, 38, 2113, 2120, 4130, 4132, 4134], [18, 33, 1028, 2056, 97, 146, 545, 1284, 4114], [12, 17, 66, 768, 98, 145, 1090, 2114, 4113], [130, 1088, 4100, 642, 2178, 4101, 4108, 4133], [65, 544, 2052, 4112, 1089, 2054, 2060], [260, 520, 1026, 2176, 4097, 1042, 4129], [34, 129, 546, 2177], [1025, 2050, 4128, 1041]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNY Color02_0000_NNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 260, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 267, 545, 546, 641, 642, 1029, 1030, 1041, 1042, 1089, 1090, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
theorem Color02_0000_NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 265, 266, 268, 521, 522, 545, 546, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2055, 2120, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
private def tree02NNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 24, 544, 2055], [596, 1192, 257, 4098], [2352, 10, 129, 1028, 74, 641, 4106], [7680, 9, 36, 130, 25, 73, 265], [520, 1040, 2112, 4100, 521, 522, 776, 777, 778, 4132], [96, 640, 1280, 26, 1281, 1284, 4114, 4120, 4122], [17, 34, 72, 260, 145, 546, 1041, 2120, 4130], [12, 33, 1026, 2176, 545, 1042, 1090, 1282, 4129], [514, 1088, 4104, 642, 770, 4105, 4108, 4121], [144, 264, 1025, 4128, 266, 268, 1089], [66, 132, 768, 2056, 4097, 98, 4113], [18, 513, 146, 769], [65, 258, 4112, 97]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 265, 266, 268, 521, 522, 545, 546, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2055, 2120, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
theorem Color02_0000_NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2052, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2059, 2180, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
private def tree02NNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[66, 257, 4104, 98, 261, 769, 1281, 4120], [72, 4112, 262, 545, 641, 1030, 1284, 1286], [260, 640, 1025, 4098, 268, 1089, 1285, 4114, 4130], [7680, 18, 96, 129, 264, 133], [596, 4128, 2059], [36, 520, 1040, 2176, 38, 1041, 4132, 4134], [1192, 6, 513, 4102], [4544, 24, 34, 1028, 546, 1029], [33, 768, 1026, 2052, 776, 1042, 1090, 2180, 4129], [5, 144, 514, 1088, 37, 770, 4101, 4133], [12, 17, 258, 544, 2112, 145, 1282, 4113], [2352, 132, 4097, 134], [65, 130, 1280, 4100, 97, 146, 642, 4108]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2052, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2059, 2180, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
theorem Color02_0000_NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 265, 266, 268, 521, 522, 545, 546, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4103, 4120]
private def tree02NNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2352, 72, 640, 4103], [596, 1192, 257, 2050], [4544, 10, 33, 1028, 26, 545, 2058], [7680, 9, 34, 132, 25, 73, 265], [520, 1088, 2052, 4112, 521, 522, 776, 777, 778, 2180], [144, 544, 1280, 74, 1281, 1284, 2114, 2120, 2122], [24, 65, 130, 260, 97, 642, 1089, 2178, 4120], [12, 129, 1026, 4128, 641, 1042, 1090, 1282, 2177], [514, 1040, 2056, 546, 770, 2057, 2060, 2121], [96, 264, 1025, 2176, 266, 268, 1041], [18, 36, 768, 2049, 4104, 146, 2113], [66, 513, 98, 769], [17, 258, 2112, 145]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 265, 266, 268, 521, 522, 545, 546, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4103, 4120]
theorem Color02_0000_NNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4107, 4132]
private def tree02NNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[596, 130, 257, 1281, 2178], [6, 72, 544, 2176, 4112, 262, 1030, 1286, 2177, 2182], [260, 640, 1025, 2050, 4128, 268, 1089, 1285], [24, 65, 132, 258, 97, 1282, 2180], [2352, 12, 129, 1088, 641, 1090], [96, 144, 1280, 1284, 4107], [1192, 66, 513, 769, 2114], [514, 1028, 2112, 642, 770, 1029, 2120], [5, 520, 1026, 37, 133, 261, 2053, 2181], [4544, 33, 1040, 2052, 545, 2054, 2060], [17, 34, 2056, 4100, 98, 145, 546, 1041], [7680, 264, 38, 134], [18, 36, 768, 2049, 146, 776, 1042, 2113, 4132]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4107, 4132]
theorem Color02_0000_NNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 27, 37, 38, 97, 98, 133, 134, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4129, 4130, 4132, 4133, 4134]
private def tree02NNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 96, 132, 27], [596, 1192, 258, 2049], [2352, 6, 65, 520, 134, 1030, 4102], [36, 768, 1088, 2176, 37, 38, 776, 4132, 4133, 4134], [260, 640, 2112, 4097, 262, 268, 1284, 1286, 4129], [4544, 33, 1040, 2052, 545, 2054, 2060], [544, 1026, 4104, 133, 1090, 1282, 2053, 2177, 2180, 2181], [5, 2050, 261, 1029, 1285, 2114, 2178, 4101], [12, 514, 97, 642, 770, 1089, 2113, 4108], [72, 130, 257, 4128, 769, 1281, 2182], [144, 513, 1028, 2056, 4098, 2120, 4130], [34, 264, 1025, 4100, 98, 546], [66, 129, 1280, 4112, 641]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 27, 37, 38, 97, 98, 133, 134, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4129, 4130, 4132, 4133, 4134]
theorem Color02_0000_NNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 39, 73, 74, 145, 146, 265, 266, 268, 521, 522, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122]
private def tree02NNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 72, 144, 39], [596, 1192, 258, 2049], [2352, 10, 129, 1028, 74, 522, 4106], [24, 640, 1280, 2112, 25, 26, 1284, 4120, 4121, 4122], [264, 1088, 2176, 4097, 266, 268, 776, 778, 4113], [4544, 17, 544, 2056, 1041, 2058, 2060], [514, 1040, 4100, 73, 642, 770, 2057, 2113, 2120, 2121], [9, 2050, 265, 521, 777, 2114, 2178, 4105], [12, 1026, 145, 641, 1090, 1282, 2177, 4108], [66, 132, 257, 4112, 769, 1281, 2122], [96, 520, 1025, 2052, 4098, 2180, 4114], [18, 260, 513, 4104, 146, 1042], [65, 130, 768, 4128, 1089]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 39, 73, 74, 145, 146, 265, 266, 268, 521, 522, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122]
theorem Color02_0000_NNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 75, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
private def tree02NNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 36, 144, 75], [596, 1192, 258, 4097], [4544, 6, 17, 520, 38, 1030, 2054], [132, 768, 1040, 4128, 133, 134, 776, 2180, 2181, 2182], [260, 544, 2049, 4112, 262, 268, 1284, 1286, 2177], [2352, 129, 1088, 4100, 641, 4102, 4108], [640, 1026, 2056, 37, 1042, 1282, 4101, 4129, 4132, 4133], [5, 4098, 261, 1029, 1285, 2053, 4114, 4130], [12, 514, 145, 546, 770, 1041, 2060, 4113], [24, 34, 257, 2176, 769, 1281, 4134], [96, 513, 1028, 2050, 4104, 2178, 4120], [130, 264, 1025, 2052, 146, 642], [18, 33, 1280, 2112, 545]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 75, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
theorem Color02_0000_NNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 135, 265, 266, 268, 521, 522, 545, 546, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
private def tree02NNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 24, 96, 135], [596, 1192, 258, 4097], [4544, 10, 33, 1028, 26, 522, 2058], [72, 544, 1280, 4112, 73, 74, 1284, 2120, 2121, 2122], [264, 1040, 2049, 4128, 266, 268, 776, 778, 2113], [2352, 65, 640, 4104, 1089, 4106, 4108], [514, 1088, 2052, 25, 546, 770, 4105, 4113, 4120, 4121], [9, 4098, 265, 521, 777, 2057, 4114, 4130], [12, 1026, 97, 545, 1042, 1282, 2060, 4129], [18, 36, 257, 2112, 769, 1281, 4122], [144, 520, 1025, 2050, 4100, 2114, 4132], [66, 260, 513, 2056, 98, 1090], [17, 34, 768, 2176, 1041]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 135, 265, 266, 268, 521, 522, 545, 546, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
theorem Color02_0000_NNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 261, 262, 268, 523, 1029, 1030, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
private def tree02NNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 1040, 2052, 523], [596, 1192, 2050, 4097], [7680, 6, 24, 33, 97, 134, 262], [96, 1028, 2176, 4104, 1029, 1030, 1284, 1285, 1286, 4120], [257, 4128, 1281, 2054, 2060, 2180, 2182], [2352, 640, 1025, 4100, 1089, 4102, 4108], [130, 264, 1088, 37, 146, 2178, 4101, 4129, 4132, 4133], [5, 18, 72, 544, 133, 261, 1042, 2053, 2181, 4114], [12, 17, 66, 98, 145, 268, 1041, 2114, 4113], [34, 144, 1280, 2112, 38, 2113, 2120, 4130, 4134], [65, 132, 258, 2056, 4112, 1282], [36, 129, 768, 1026, 1090, 2177], [260, 2049, 4098]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 38, 97, 98, 133, 134, 145, 146, 261, 262, 268, 523, 1029, 1030, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
theorem Color02_0000_NNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 265, 266, 268, 521, 522, 545, 546, 641, 642, 769, 770, 776, 777, 778, 1031, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
private def tree02NNNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 544, 2056, 1031], [596, 1192, 2050, 4097], [7680, 10, 17, 36, 74, 145, 266], [144, 520, 2112, 4128, 521, 522, 776, 777, 778, 4132], [257, 4112, 769, 2058, 2060, 2120, 2122], [2352, 513, 1088, 4104, 641, 4106, 4108], [66, 260, 640, 25, 98, 2114, 4105, 4113, 4120, 4121], [9, 132, 4098, 73, 265, 2057, 2121, 4114, 4130], [12, 33, 130, 97, 146, 268, 545, 2178, 4129], [18, 96, 768, 2176, 26, 2177, 2180, 4122], [72, 129, 258, 1040, 2052, 770], [24, 65, 514, 1280, 4100, 546, 642, 2113], [34, 264, 2049]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 73, 74, 97, 98, 145, 146, 265, 266, 268, 521, 522, 545, 546, 641, 642, 769, 770, 776, 777, 778, 1031, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
theorem Color02_0000_NNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 25, 26, 73, 74, 97, 98, 145, 146, 265, 266, 268, 521, 522, 545, 546, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
private def tree02NNNNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[596, 1192, 258, 2049], [10, 65, 2176, 4112, 97, 266, 522, 778, 1089, 2180], [72, 144, 768, 1025, 2050, 4128, 2122, 4132], [7680, 33, 132, 26, 74], [24, 66, 513, 1280, 98, 641, 2114, 4120], [12, 18, 96, 257, 146, 769, 1281, 2060, 4108], [2352, 640, 4104, 7], [4544, 544, 1028, 2056, 545, 2058], [520, 1026, 2052, 4097, 1042, 1090, 1282, 4129], [514, 1040, 4100, 73, 546, 642, 770, 2057, 2113, 2120, 2121], [9, 36, 130, 1088, 25, 265, 521, 777, 2178, 4105, 4121], [17, 34, 264, 2112, 145, 268, 776, 1041, 4113], [129, 260, 4098, 1284, 2177, 4106, 4114, 4122, 4130]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 25, 26, 73, 74, 97, 98, 145, 146, 265, 266, 268, 521, 522, 545, 546, 641, 642, 769, 770, 776, 777, 778, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4120, 4121, 4122, 4129, 4130, 4132]
theorem Color02_0000_NNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color02_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 11, 37, 38, 97, 98, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
private def tree02NNNNNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[17, 132, 514, 2056, 546, 770, 2120, 4113], [6, 520, 1025, 38, 134, 262, 1041, 1089, 2054, 2182, 4102, 4134], [513, 1026, 2052, 4128, 1042, 1090, 1282, 2060, 2180], [4544, 36, 1040, 2049], [2352, 5, 72, 130, 642, 1029, 4101], [596, 1192, 258, 4097], [7680, 96, 144, 260, 11], [66, 257, 544, 2176, 4112, 261, 1281, 1285, 4120], [24, 33, 1280, 2050, 37, 545, 2114, 2178, 4129, 4133], [18, 768, 2112, 4100, 146, 769, 4108, 4132], [264, 1088, 4098, 133, 776, 2053, 2181, 4114], [65, 640, 1028, 4104, 97, 1030, 1284, 1286, 2113], [12, 34, 129, 98, 145, 268, 641, 2177, 4130]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass02NNNNNNNNNNNNNNNNNNNNNNNY : fastAccepted Color02_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal tree02NNNNNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint02NNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree02NNNNNNNNNNNNNNNNNNNNNNNY Color02_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass02NNNNNNNNNNNNNNNNNNNNNNNY


def Color02_0000_NNNNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [596, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 24, 33, 34, 36, 65, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 11, 37, 38, 97, 98, 133, 134, 145, 146, 261, 262, 268, 545, 546, 641, 642, 769, 770, 776, 1029, 1030, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 2181, 2182, 4101, 4102, 4108, 4113, 4114, 4120, 4129, 4130, 4132, 4133, 4134]
theorem Color02_0000_NNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color02_0000_NNNNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint02NNNNNNNNNNNNNNNNNNNNNNNY F lin cover

end EFLFiveAnchors
