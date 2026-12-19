module
public import EFL13.SixAnchors.ColorFast
public import EFL13.FiveAnchors.Data00
@[expose] public section

namespace EFLFiveAnchors
open EFLTree
open EFLSixAnchors
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def Color00_0000_YActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 103, 145, 146, 148, 265, 266, 268, 641, 642, 644, 769, 770, 772, 1041, 1042, 1044, 1281, 1282, 1284, 2057, 2058, 2060, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116]
private def tree00Y : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 144, 264, 103], [600, 130, 257, 4100, 1281, 2178], [1192, 18, 513, 2052, 769, 4114], [2352, 10, 129, 1028, 641, 4106], [4544, 544, 1040, 2050, 1041, 1044, 2058], [12, 768, 1088, 145, 146, 2060, 4108], [2176, 4112, 265, 266, 4116], [9, 516, 1026, 644, 772, 1042, 2057, 4105], [260, 514, 2112, 4097, 268, 642, 1284, 4113], [20, 258, 2049, 4104, 770, 1282, 2177], [132, 1025, 4098, 148, 2180], [17, 640, 1280, 2056, 4128], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00Y : fastAccepted Color00_0000_YActiveInternal tree00Y = true := by decide +kernel
private theorem paint00Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_YActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00Y Color00_0000_YActiveInternal cover pass00Y


def Color00_0000_YActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 103, 145, 146, 148, 265, 266, 268, 641, 642, 644, 769, 770, 772, 1041, 1042, 1044, 1281, 1282, 1284, 2057, 2058, 2060, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116]
theorem Color00_0000_Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_YActive) : Colourable 13 13 F :=
  paint00Y F lin cover

private def Color00_0000_NYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 33, 34, 36, 65, 66, 68, 96, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 151, 265, 266, 268, 545, 546, 548, 769, 770, 772, 1089, 1090, 1092, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2116, 4105, 4106, 4108, 4129, 4130, 4132]
private def tree00NY : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 96, 264, 151], [600, 258, 2052, 4097, 1282, 4129], [1192, 66, 257, 4100, 769, 2114], [2352, 9, 516, 1026, 1090, 4105], [4544, 10, 513, 1028, 545, 2058], [768, 1040, 2056, 97, 98, 2060], [36, 2176, 100, 265, 266, 548, 4132], [68, 514, 2049, 4112, 546, 770, 1092, 2057], [640, 1025, 2112, 4098, 1281, 2116, 4106, 4130], [34, 65, 260, 4104, 772, 1284, 2113], [12, 544, 1088, 2050, 268, 1089, 4108], [1280, 4128], [33]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NY : fastAccepted Color00_0000_NYActiveInternal tree00NY = true := by decide +kernel
private theorem paint00NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NY Color00_0000_NYActiveInternal cover pass00NY


def Color00_0000_NYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 33, 34, 36, 65, 66, 68, 96, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 151, 265, 266, 268, 545, 546, 548, 769, 770, 772, 1089, 1090, 1092, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2116, 4105, 4106, 4108, 4129, 4130, 4132]
theorem Color00_0000_NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NYActive) : Colourable 13 13 F :=
  paint00NY F lin cover

private def Color00_0000_NNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 145, 146, 148, 271, 545, 546, 548, 641, 642, 644, 1041, 1042, 1044, 1089, 1090, 1092, 2113, 2114, 2116, 2177, 2178, 2180, 4113, 4114, 4116, 4129, 4130, 4132]
private def tree00NNY : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 96, 144, 271], [600, 130, 1028, 4097, 2178, 4129], [1192, 17, 516, 2050, 2114, 4113], [2352, 66, 129, 4100, 641, 1090], [4544, 18, 513, 2052, 545, 1042], [640, 1040, 2056, 97, 98, 1044], [36, 1280, 100, 145, 146, 548, 4132], [68, 514, 1025, 4104, 546, 642, 1041, 2116], [768, 1088, 2049, 4098, 1092, 2177, 4114, 4130], [34, 65, 132, 4112, 644, 1089, 2180], [20, 544, 1026, 2112, 148, 2113, 4116], [2176, 4128], [33]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNY : fastAccepted Color00_0000_NNYActiveInternal tree00NNY = true := by decide +kernel
private theorem paint00NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNY Color00_0000_NNYActiveInternal cover pass00NNY


def Color00_0000_NNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 145, 146, 148, 271, 545, 546, 548, 641, 642, 644, 1041, 1042, 1044, 1089, 1090, 1092, 2113, 2114, 2116, 2177, 2178, 2180, 4113, 4114, 4116, 4129, 4130, 4132]
theorem Color00_0000_NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNYActive) : Colourable 13 13 F :=
  paint00NNY F lin cover

private def Color00_0000_NNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 145, 146, 148, 265, 266, 268, 551, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116]
private def tree00NNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 1040, 2056, 551], [600, 129, 1026, 4100, 1282, 2177], [1192, 66, 260, 4097, 2114, 4113], [2352, 9, 640, 1088, 1090, 1092, 4105], [7680, 17, 68, 258, 145, 266], [768, 2112, 4104, 1041, 1042, 2116], [20, 96, 148, 1044, 2057, 2058, 4116], [18, 257, 2052, 265, 1281, 2180, 4114], [10, 132, 1280, 2049, 2113, 4106], [12, 130, 1025, 146, 268, 1089, 2060, 4108], [65, 144, 264, 1028, 2050, 4128], [2176, 4112, 1284, 2178], [4098]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNY : fastAccepted Color00_0000_NNNYActiveInternal tree00NNNY = true := by decide +kernel
private theorem paint00NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNY Color00_0000_NNNYActiveInternal cover pass00NNNY


def Color00_0000_NNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 145, 146, 148, 265, 266, 268, 551, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116]
theorem Color00_0000_NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNYActive) : Colourable 13 13 F :=
  paint00NNNY F lin cover

private def Color00_0000_NNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 144, 257, 258, 260, 264, 544, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 265, 266, 268, 647, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2116, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
private def tree00NNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2352, 1088, 4104, 647], [600, 258, 2052, 4097, 1282, 4129], [1192, 260, 2049, 4098, 2113, 4114], [4544, 9, 18, 36, 1042, 2057], [7680, 10, 20, 65, 97, 266], [144, 264, 4128, 1089, 1090, 4132], [544, 1028, 2176, 1044, 1092, 1284, 4105, 4106], [34, 68, 257, 265, 1281, 2116, 4130], [17, 96, 768, 2050, 100, 1041, 2058, 4113], [12, 66, 1025, 4112, 98, 268, 2060], [33, 1040, 2112, 4100, 2114, 4108], [1026, 2056, 4116], [1280]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNY : fastAccepted Color00_0000_NNNNYActiveInternal tree00NNNNY = true := by decide +kernel
private theorem paint00NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNY Color00_0000_NNNNYActiveInternal cover pass00NNNNY


def Color00_0000_NNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 144, 257, 258, 260, 264, 544, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 265, 266, 268, 647, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2116, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
theorem Color00_0000_NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNYActive) : Colourable 13 13 F :=
  paint00NNNNY F lin cover

private def Color00_0000_NNNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 264, 544, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 145, 146, 148, 775, 1041, 1042, 1044, 1089, 1090, 1092, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
private def tree00NNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1192, 2112, 4112, 775], [600, 1028, 2176, 4097, 2178, 4129], [2352, 10, 640, 1025, 4100, 1089], [4544, 36, 1026, 2049, 1042, 2057], [7680, 12, 18, 65, 97, 146], [264, 1040, 4128, 2113, 2114, 4132], [68, 100, 1092, 2116, 4113, 4114], [17, 96, 2056, 145, 1041, 2058, 2060], [9, 66, 144, 2052, 98, 1090, 4105], [20, 34, 129, 1044, 2177, 4130], [33, 132, 1088, 4098, 148, 2180, 4106], [130, 544, 1280, 4108, 4116], [2050, 4104]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNNY : fastAccepted Color00_0000_NNNNNYActiveInternal tree00NNNNNY = true := by decide +kernel
private theorem paint00NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNNY Color00_0000_NNNNNYActiveInternal cover pass00NNNNNY


def Color00_0000_NNNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 264, 544, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 145, 146, 148, 775, 1041, 1042, 1044, 1089, 1090, 1092, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
theorem Color00_0000_NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNYActive) : Colourable 13 13 F :=
  paint00NNNNNY F lin cover

private def Color00_0000_NNNNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 265, 266, 268, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1047, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4105, 4106, 4108, 4129, 4130, 4132]
private def tree00NNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 544, 2056, 1047], [600, 33, 260, 2050, 2178, 4129], [1192, 514, 2049, 4100, 770, 2113], [2352, 68, 130, 4104, 642, 4105], [7680, 10, 65, 132, 97, 266], [12, 144, 1088, 268, 545, 546, 2060, 4108], [36, 1280, 100, 548, 2057, 2058, 4132], [66, 257, 4112, 98, 265, 769, 2114], [129, 516, 4098, 772, 2177, 4106, 4130], [34, 264, 513, 2052, 2116, 2180], [258, 640, 2112, 4128, 641, 644], [96, 768, 2176, 4097], [9]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNNNY : fastAccepted Color00_0000_NNNNNNYActiveInternal tree00NNNNNNY = true := by decide +kernel
private theorem paint00NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNNNY Color00_0000_NNNNNNYActiveInternal cover pass00NNNNNNY


def Color00_0000_NNNNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 265, 266, 268, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1047, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4105, 4106, 4108, 4129, 4130, 4132]
theorem Color00_0000_NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNYActive) : Colourable 13 13 F :=
  paint00NNNNNNY F lin cover

private def Color00_0000_NNNNNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1040, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 145, 146, 148, 265, 266, 268, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1095, 2057, 2058, 2060, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
private def tree00NNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2352, 640, 4104, 1095], [600, 260, 2049, 4098, 2177, 4130], [1192, 258, 2052, 4097, 770, 4113], [4544, 9, 20, 34, 546, 2057], [7680, 10, 36, 129, 145, 266], [96, 264, 4112, 641, 642, 4116], [516, 1040, 2112, 548, 644, 772, 4105, 4106], [18, 132, 257, 265, 769, 2180, 4114], [33, 144, 1280, 2050, 148, 545, 2058, 4129], [12, 130, 513, 4128, 146, 268, 2060], [17, 544, 2176, 4100, 2178, 4108], [514, 2056, 4132], [768]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNNNNY : fastAccepted Color00_0000_NNNNNNNYActiveInternal tree00NNNNNNNY = true := by decide +kernel
private theorem paint00NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNNNNY Color00_0000_NNNNNNNYActiveInternal cover pass00NNNNNNNY


def Color00_0000_NNNNNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1040, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 145, 146, 148, 265, 266, 268, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1095, 2057, 2058, 2060, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
theorem Color00_0000_NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNYActive) : Colourable 13 13 F :=
  paint00NNNNNNNY F lin cover

private def Color00_0000_NNNNNNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 264, 513, 514, 516, 544, 640, 768, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 145, 146, 148, 545, 546, 548, 641, 642, 644, 1287, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
private def tree00NNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[600, 2176, 4128, 1287], [1192, 768, 2049, 4112, 2113, 4114, 4116], [2352, 68, 513, 4098, 641, 4106], [4544, 12, 18, 33, 545, 2060], [7680, 65, 144, 264, 97, 146, 148], [96, 1040, 4104, 2177, 2178, 2180], [132, 2112, 644, 4129, 4130], [17, 66, 4100, 145, 2114, 4108, 4132], [9, 36, 514, 100, 642, 2057, 4105], [10, 640, 2052, 4097, 2116, 4113], [129, 516, 1088, 2050, 548, 2058], [20, 34, 2056, 98, 546], [130, 544]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNNNNNY : fastAccepted Color00_0000_NNNNNNNNYActiveInternal tree00NNNNNNNNY = true := by decide +kernel
private theorem paint00NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNNNNNY Color00_0000_NNNNNNNNYActiveInternal cover pass00NNNNNNNNY


def Color00_0000_NNNNNNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 264, 513, 514, 516, 544, 640, 768, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 145, 146, 148, 545, 546, 548, 641, 642, 644, 1287, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
theorem Color00_0000_NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNYActive) : Colourable 13 13 F :=
  paint00NNNNNNNNY F lin cover

private def Color00_0000_NNNNNNNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 145, 146, 148, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2063, 4113, 4114, 4116, 4129, 4130, 4132]
private def tree00NNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 544, 1040, 2063], [600, 132, 1026, 4128, 1282, 4129], [1192, 17, 68, 258, 770, 4113], [2352, 514, 1088, 4104, 642, 1089, 1092], [7680, 18, 33, 260, 97, 146], [20, 1280, 2112, 148, 545, 546, 4116], [36, 264, 2176, 100, 548, 1041, 1042, 4132], [66, 129, 4100, 98, 145, 641, 1090], [257, 516, 4098, 644, 1281, 4114, 4130], [34, 640, 1028, 4097, 1044, 1284], [96, 130, 513, 4112, 769], [144, 768, 1025, 772], [65]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNNNNNNY : fastAccepted Color00_0000_NNNNNNNNNYActiveInternal tree00NNNNNNNNNY = true := by decide +kernel
private theorem paint00NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNNNNNNY Color00_0000_NNNNNNNNNYActiveInternal cover pass00NNNNNNNNNY


def Color00_0000_NNNNNNNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 145, 146, 148, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2063, 4113, 4114, 4116, 4129, 4130, 4132]
theorem Color00_0000_NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNYActive) : Colourable 13 13 F :=
  paint00NNNNNNNNNY F lin cover

private def Color00_0000_NNNNNNNNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 145, 146, 148, 265, 266, 268, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1041, 1042, 1044, 1281, 1282, 1284, 2119, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
private def tree00NNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1192, 768, 4112, 2119], [600, 258, 2176, 4128, 1282, 4129, 4132], [2352, 129, 1028, 4098, 641, 4106], [4544, 12, 513, 1026, 545, 1042], [7680, 10, 17, 36, 145, 266], [20, 96, 2056, 148, 769, 770, 1044, 4116], [260, 544, 268, 1284, 4113, 4114], [34, 144, 257, 265, 546, 1281, 4130], [9, 130, 516, 1280, 146, 548, 4105], [514, 1025, 4100, 642, 1041, 4108], [18, 132, 264, 1088, 4097, 644], [33, 640, 1040, 4104], [772]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNNNNNNNY : fastAccepted Color00_0000_NNNNNNNNNNYActiveInternal tree00NNNNNNNNNNY = true := by decide +kernel
private theorem paint00NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNNNNNNNY Color00_0000_NNNNNNNNNNYActiveInternal cover pass00NNNNNNNNNNY


def Color00_0000_NNNNNNNNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 145, 146, 148, 265, 266, 268, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1041, 1042, 1044, 1281, 1282, 1284, 2119, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
theorem Color00_0000_NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint00NNNNNNNNNNY F lin cover

private def Color00_0000_NNNNNNNNNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 265, 266, 268, 545, 546, 548, 769, 770, 772, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2183, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
private def tree00NNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[600, 1280, 4128, 2183], [1192, 257, 2112, 4112, 769, 4114, 4116], [2352, 65, 516, 4098, 1089, 4106], [4544, 513, 1040, 2056, 545, 1042, 1044], [7680, 12, 18, 33, 97, 268], [144, 544, 4104, 1281, 1282, 1284], [768, 1028, 1092, 4129, 4130], [9, 36, 66, 265, 548, 1090, 4105], [17, 514, 4100, 770, 1041, 4108, 4132], [10, 260, 1088, 4097, 772, 4113], [68, 258, 640, 1025, 100, 266], [20, 34, 264, 98, 546], [96, 1026]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNNNNNNNNY : fastAccepted Color00_0000_NNNNNNNNNNNYActiveInternal tree00NNNNNNNNNNNY = true := by decide +kernel
private theorem paint00NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNNNNNNNNY Color00_0000_NNNNNNNNNNNYActiveInternal cover pass00NNNNNNNNNNNY


def Color00_0000_NNNNNNNNNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 97, 98, 100, 265, 266, 268, 545, 546, 548, 769, 770, 772, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2183, 4105, 4106, 4108, 4113, 4114, 4116, 4129, 4130, 4132]
theorem Color00_0000_NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint00NNNNNNNNNNNY F lin cover

private def Color00_0000_NNNNNNNNNNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4112, 4128, 97, 98, 100, 145, 146, 148, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2113, 2114, 2116, 2177, 2178, 2180, 4111]
private def tree00NNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2352, 640, 1088, 4111], [600, 36, 1026, 2049, 1282, 2177], [1192, 20, 65, 258, 770, 2113], [4544, 18, 544, 2056, 545, 548, 1042], [7680, 33, 130, 260, 97, 146], [1280, 2112, 4112, 641, 642, 1284], [516, 4128, 644, 772, 1089, 1090], [17, 34, 264, 2052, 145, 546, 1041, 2116], [513, 1040, 2050, 769, 1044, 2114, 2178], [66, 132, 1025, 98, 148, 1281, 2180], [68, 257, 514, 2176, 100, 1092], [96, 129, 768, 1028], [144]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNNNNNNNNNY : fastAccepted Color00_0000_NNNNNNNNNNNNYActiveInternal tree00NNNNNNNNNNNNY = true := by decide +kernel
private theorem paint00NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNNNNNNNNNY Color00_0000_NNNNNNNNNNNNYActiveInternal cover pass00NNNNNNNNNNNNY


def Color00_0000_NNNNNNNNNNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 17, 18, 20, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4112, 4128, 97, 98, 100, 145, 146, 148, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2113, 2114, 2116, 2177, 2178, 2180, 4111]
theorem Color00_0000_NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint00NNNNNNNNNNNNY F lin cover

private def Color00_0000_NNNNNNNNNNNNNYActiveInternal : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4104, 4128, 97, 98, 100, 265, 266, 268, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1089, 1090, 1092, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4119]
private def tree00NNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1192, 768, 2112, 4119], [600, 258, 2176, 4128, 1282, 2177, 2180], [2352, 12, 513, 1026, 641, 1090], [4544, 33, 1028, 2050, 545, 2058], [7680, 10, 65, 132, 97, 266], [68, 144, 4104, 100, 769, 770, 1092, 2116], [260, 544, 268, 1284, 2113, 2114], [96, 130, 257, 516, 1040, 265, 2178], [9, 34, 640, 1280, 98, 644, 2057], [514, 1025, 2052, 546, 642, 1089, 1281, 2060], [36, 66, 264, 2049, 548], [129, 1088, 2056, 772], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass00NNNNNNNNNNNNNY : fastAccepted Color00_0000_NNNNNNNNNNNNNYActiveInternal tree00NNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint00NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree00NNNNNNNNNNNNNY Color00_0000_NNNNNNNNNNNNNYActiveInternal cover pass00NNNNNNNNNNNNNY


def Color00_0000_NNNNNNNNNNNNNYActive : List Nat := [600, 1192, 2352, 4544, 7680, 9, 10, 12, 33, 34, 36, 65, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4104, 4128, 97, 98, 100, 265, 266, 268, 545, 546, 548, 641, 642, 644, 769, 770, 772, 1089, 1090, 1092, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4119]
theorem Color00_0000_NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color00_0000_NNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint00NNNNNNNNNNNNNY F lin cover

end EFLFiveAnchors
