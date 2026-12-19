module
public import EFL13.SixAnchors.ColorFast
public import EFL13.FiveAnchors.Data01
@[expose] public section

namespace EFLFiveAnchors
open EFLTree
open EFLSixAnchors
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def Color01_0000_YActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4128, 641, 642, 656, 769, 770, 776, 1089, 1090, 1104, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4127]
private def tree01Y : EFLTwoFivesTwoQuads.Tree := .leaf [[1280, 2176, 4127], [4544, 33, 514, 1040, 2056], [7680, 34, 65, 144, 264], [612, 130, 1025, 1281, 2178], [1192, 257, 2050, 769, 2114], [2352, 66, 513, 641, 1090], [260, 640, 2112, 4128, 642, 656, 1284, 2113, 2120], [132, 768, 1088, 770, 776, 1089, 1104, 2180], [80, 520, 1026, 2049, 1282, 2177], [72, 129, 258, 528, 2052], [1028], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01Y : fastAccepted Color01_0000_YActiveInternal tree01Y = true := by decide +kernel
private theorem paint01Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_YActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01Y Color01_0000_YActiveInternal cover pass01Y


def Color01_0000_YActive : List Nat := [612, 1192, 2352, 4544, 7680, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4128, 641, 642, 656, 769, 770, 776, 1089, 1090, 1104, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4127]
theorem Color01_0000_Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_YActive) : Colourable 13 13 F :=
  paint01Y F lin cover

private def Color01_0000_NYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 31, 641, 642, 656, 769, 770, 776, 1089, 1090, 1104, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4129, 4130]
private def tree01NY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 31], [612, 129, 258, 4112, 1282, 2177], [1192, 768, 2050, 4100, 769, 2114], [2352, 513, 1026, 4104, 641, 1090], [260, 640, 2112, 4097, 642, 656, 1284, 2120, 4129], [520, 1088, 2176, 4128, 776, 1089, 1104, 2178, 2180], [7680, 34, 72, 132, 257], [65, 514, 1040, 770, 2113], [528, 1025, 2052, 4098, 1281, 4130], [66, 144, 264, 1028, 2049], [33, 80, 130, 1280, 2056], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NY : fastAccepted Color01_0000_NYActiveInternal tree01NY = true := by decide +kernel
private theorem paint01NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NY Color01_0000_NYActiveInternal cover pass01NY


def Color01_0000_NYActive : List Nat := [612, 1192, 2352, 4544, 7680, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 31, 641, 642, 656, 769, 770, 776, 1089, 1090, 1104, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4129, 4130]
theorem Color01_0000_NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NYActive) : Colourable 13 13 F :=
  paint01NY F lin cover

private def Color01_0000_NNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 20, 33, 34, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 91, 133, 134, 148, 261, 262, 268, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1281, 1282, 1284, 2053, 2054, 2060, 2177, 2178, 2180, 4101, 4102, 4108, 4116, 4129, 4130]
private def tree01NNY : EFLTwoFivesTwoQuads.Tree := .leaf [[260, 2176, 4128, 91, 1284], [612, 1026, 2049, 4104, 1282, 2177], [4544, 1028, 2056, 1029, 1030, 1044], [1192, 5, 514, 4112, 261, 2053], [2352, 132, 520, 1088, 133, 134], [7680, 20, 34, 257, 148], [12, 144, 513, 4098, 268, 2060, 4130], [6, 129, 1040, 262, 641, 2054, 4102], [768, 2052, 769, 770, 776, 2180], [130, 1025, 2112, 4100, 642, 1281, 4108, 4116], [528, 1280, 2050, 4097, 2178, 4101, 4129], [33, 258, 640, 656], [264]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNY : fastAccepted Color01_0000_NNYActiveInternal tree01NNY = true := by decide +kernel
private theorem paint01NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNY Color01_0000_NNYActiveInternal cover pass01NNY


def Color01_0000_NNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 20, 33, 34, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 91, 133, 134, 148, 261, 262, 268, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1281, 1282, 1284, 2053, 2054, 2060, 2177, 2178, 2180, 4101, 4102, 4108, 4116, 4129, 4130]
theorem Color01_0000_NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNYActive) : Colourable 13 13 F :=
  paint01NNY F lin cover

private def Color01_0000_NNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 24, 33, 34, 65, 66, 72, 80, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 73, 74, 88, 151, 265, 266, 268, 521, 522, 536, 769, 770, 776, 1089, 1090, 1104, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 4105, 4106, 4108, 4120, 4129, 4130]
private def tree01NNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[264, 2112, 4128, 151, 776], [1192, 514, 2049, 4100, 770, 2113], [4544, 520, 2052, 521, 522, 536], [612, 9, 1026, 4112, 265, 2057], [2352, 72, 640, 1028, 73, 74], [7680, 24, 34, 257, 88], [12, 80, 1025, 4098, 268, 2060, 4130], [10, 65, 528, 266, 1089, 2058, 4106], [1280, 2056, 1281, 1282, 1284, 2120], [66, 513, 2176, 4104, 769, 1090, 4108, 4120], [768, 1040, 2050, 4097, 2114, 4105, 4129], [33, 258, 1088, 1104], [260]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNY : fastAccepted Color01_0000_NNNYActiveInternal tree01NNNY = true := by decide +kernel
private theorem paint01NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNY Color01_0000_NNNYActiveInternal cover pass01NNNY


def Color01_0000_NNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 24, 33, 34, 65, 66, 72, 80, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 73, 74, 88, 151, 265, 266, 268, 521, 522, 536, 769, 770, 776, 1089, 1090, 1104, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 4105, 4106, 4108, 4120, 4129, 4130]
theorem Color01_0000_NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNYActive) : Colourable 13 13 F :=
  paint01NNNY F lin cover

private def Color01_0000_NNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 81, 82, 88, 145, 146, 148, 271, 529, 530, 536, 641, 642, 656, 1041, 1042, 1044, 1089, 1090, 1104, 2113, 2114, 2120, 2177, 2178, 2180, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[144, 1088, 4128, 271, 656], [2352, 514, 1025, 4100, 642, 1089], [4544, 528, 1028, 529, 530, 536], [612, 17, 2050, 4104, 145, 1041], [1192, 80, 768, 2052, 81, 82], [7680, 24, 34, 129, 88], [20, 72, 2049, 4098, 148, 1044, 4130], [18, 65, 520, 146, 1042, 2113, 4114], [1040, 2176, 1104, 2177, 2178, 2180], [66, 513, 1280, 4112, 641, 2114, 4116, 4120], [640, 1026, 2056, 4097, 1090, 4113, 4129], [33, 130, 2112, 2120], [132]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNY : fastAccepted Color01_0000_NNNNYActiveInternal tree01NNNNY = true := by decide +kernel
private theorem paint01NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNY Color01_0000_NNNNYActiveInternal cover pass01NNNNY


def Color01_0000_NNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 81, 82, 88, 145, 146, 148, 271, 529, 530, 536, 641, 642, 656, 1041, 1042, 1044, 1089, 1090, 1104, 2113, 2114, 2120, 2177, 2178, 2180, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNYActive) : Colourable 13 13 F :=
  paint01NNNNY F lin cover

private def Color01_0000_NNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 20, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 133, 134, 148, 261, 262, 268, 539, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4101, 4102, 4108, 4116, 4129, 4130]
private def tree01NNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1280, 2052, 4128, 539, 2180], [612, 130, 257, 4104, 1281, 2178], [7680, 132, 264, 133, 134, 148], [1192, 5, 66, 4112, 261, 2053], [2352, 72, 640, 1028, 1029, 1030], [4544, 20, 34, 2049, 1044], [12, 65, 1040, 4098, 268, 2060, 4130], [6, 144, 1025, 262, 1089, 2054, 4102], [260, 2112, 1284, 2113, 2114, 2120], [129, 768, 1026, 4100, 1090, 2177, 4108, 4116], [80, 258, 2176, 4097, 1282, 4101, 4129], [33, 1088, 2050, 1104], [2056]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNY : fastAccepted Color01_0000_NNNNNYActiveInternal tree01NNNNNY = true := by decide +kernel
private theorem paint01NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNY Color01_0000_NNNNNYActiveInternal cover pass01NNNNNY


def Color01_0000_NNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 20, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 133, 134, 148, 261, 262, 268, 539, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4101, 4102, 4108, 4116, 4129, 4130]
theorem Color01_0000_NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNY F lin cover

private def Color01_0000_NNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 73, 74, 88, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1047, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4105, 4106, 4108, 4120, 4129, 4130]
private def tree01NNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[768, 2056, 4128, 1047, 2120], [1192, 66, 257, 4100, 769, 2114], [7680, 72, 260, 73, 74, 88], [612, 9, 130, 4112, 265, 2057], [2352, 132, 520, 1088, 521, 522], [4544, 24, 34, 2049, 536], [12, 129, 528, 4098, 268, 2060, 4130], [10, 80, 513, 266, 641, 2058, 4106], [264, 2176, 776, 2177, 2178, 2180], [65, 514, 1280, 4104, 642, 2113, 4108, 4120], [144, 258, 2112, 4097, 770, 4105, 4129], [33, 640, 2050, 656], [2052]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNY : fastAccepted Color01_0000_NNNNNNYActiveInternal tree01NNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNY Color01_0000_NNNNNNYActiveInternal cover pass01NNNNNNY


def Color01_0000_NNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 73, 74, 88, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1047, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4105, 4106, 4108, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNY F lin cover

private def Color01_0000_NNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 81, 82, 88, 145, 146, 148, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2063, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[640, 1040, 4128, 1104, 2063], [2352, 66, 129, 4100, 641, 1090], [7680, 80, 132, 81, 82, 88], [612, 17, 258, 4104, 145, 1041], [1192, 260, 528, 2112, 529, 530], [4544, 24, 34, 1025, 536], [20, 257, 520, 4098, 148, 1044, 4130], [18, 72, 513, 146, 769, 1042, 4114], [144, 1280, 656, 1281, 1282, 1284], [65, 514, 2176, 4112, 770, 1089, 4116, 4120], [130, 264, 1088, 4097, 642, 4113, 4129], [33, 768, 1026, 776], [1028]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNY : fastAccepted Color01_0000_NNNNNNNYActiveInternal tree01NNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNY Color01_0000_NNNNNNNYActiveInternal cover pass01NNNNNNNY


def Color01_0000_NNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 81, 82, 88, 145, 146, 148, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2063, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4112, 4128, 81, 82, 88, 145, 146, 148, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4111]
private def tree01NNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2352, 640, 1088, 4111], [4544, 17, 34, 2056, 529, 1041], [7680, 66, 129, 260, 145], [612, 130, 257, 146, 1281, 2178], [1192, 18, 513, 2052, 82, 769], [80, 4128, 88, 641, 642, 1104], [20, 520, 148, 776, 1089, 1090], [264, 1040, 2049, 1042, 1044, 2113, 2177], [33, 528, 1280, 2112, 530, 536, 656, 1284], [65, 258, 2176, 81, 770, 1282, 2180], [24, 132, 768, 1025, 2050, 2114], [72, 144, 1026, 2120], [514, 1028, 4112]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNYActiveInternal tree01NNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNY Color01_0000_NNNNNNNNYActiveInternal cover pass01NNNNNNNNY


def Color01_0000_NNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4112, 4128, 81, 82, 88, 145, 146, 148, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2113, 2114, 2120, 2177, 2178, 2180, 4111]
theorem Color01_0000_NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4104, 4128, 73, 74, 88, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1089, 1090, 1104, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4119]
private def tree01NNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1192, 768, 2112, 4119], [4544, 9, 34, 1040, 521, 2057], [7680, 66, 132, 257, 265], [612, 129, 258, 266, 1282, 2177], [2352, 10, 513, 1028, 74, 641], [72, 4128, 88, 769, 770, 2120], [12, 528, 268, 656, 2113, 2114], [144, 1025, 2056, 1089, 1281, 2058, 2060], [33, 520, 1088, 2176, 522, 536, 776, 2180], [65, 130, 1280, 73, 642, 1284, 2178], [24, 260, 640, 1026, 2049, 1090], [80, 264, 2050, 1104], [514, 2052, 4104]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNYActiveInternal tree01NNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNY Color01_0000_NNNNNNNNNYActiveInternal cover pass01NNNNNNNNNY


def Color01_0000_NNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4104, 4128, 73, 74, 88, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1089, 1090, 1104, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4119]
theorem Color01_0000_NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 20, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4128, 133, 134, 148, 261, 262, 268, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4123]
private def tree01NNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[129, 258, 2056, 2060, 2120], [6, 80, 768, 134, 776, 1104, 2054], [260, 513, 1040, 2112, 262, 268, 641], [4544, 2052], [2352, 66, 132, 520, 1025], [72, 130, 261, 642, 1029, 1281, 1284, 2178], [12, 144, 514, 1088, 2049, 4128, 770], [612, 1280, 4123], [34, 65, 640, 4100, 656, 1089, 2113], [1192, 5, 2050, 2114], [7680, 20, 33, 264, 148], [257, 1028, 2176, 769, 1030, 1044], [528, 1026, 133, 1090, 1282, 2053, 2177, 2180]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNYActiveInternal tree01NNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNY Color01_0000_NNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNY


def Color01_0000_NNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 20, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4128, 133, 134, 148, 261, 262, 268, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4123]
theorem Color01_0000_NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 3, 6, 10, 18, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4098, 4128, 35, 67, 74, 82, 131, 134, 146, 259, 262, 266, 515, 522, 530, 641, 642, 656, 769, 770, 776, 1027, 1030, 1042, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2054, 2058, 2113, 2114, 2120, 2177, 2178, 2180, 4125, 4130]
private def tree01NNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[612, 1280, 2049, 1282], [4544, 34, 520, 1040, 2052, 35], [7680, 130, 264, 131, 134, 146], [1192, 3, 67, 259, 515, 2051], [2352, 66, 513, 74, 641], [6, 33, 640, 1088, 656, 2054], [65, 144, 258, 4128, 262, 266, 770, 1089, 2113], [72, 132, 257, 4098, 769, 1281, 2120, 4130], [514, 2112, 642, 4125], [260, 528, 1025, 2050, 2058, 2114, 2178], [768, 1026, 776, 1027, 1030, 1042, 1090], [18, 129, 1028, 2056, 82, 530, 1284], [10, 80, 2176, 522, 1104, 2177, 2180]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNY Color01_0000_NNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 3, 6, 10, 18, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4098, 4128, 35, 67, 74, 82, 131, 134, 146, 259, 262, 266, 515, 522, 530, 641, 642, 656, 769, 770, 776, 1027, 1030, 1042, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2054, 2058, 2113, 2114, 2120, 2177, 2178, 2180, 4125, 4130]
theorem Color01_0000_NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 3, 5, 9, 17, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4128, 35, 67, 73, 81, 131, 133, 145, 259, 261, 265, 515, 521, 529, 641, 642, 656, 769, 770, 776, 1027, 1029, 1041, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2113, 2114, 2120, 2177, 2178, 2180, 4126, 4129]
private def tree01NNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[612, 17, 258, 2056, 145, 1041], [1192, 5, 514, 770], [768, 1040, 2049, 776, 2051, 2053, 2113, 2177], [7680, 3, 264, 35, 67, 131], [4544, 520, 1025, 2050, 1029], [72, 257, 528, 1026, 2176, 261], [144, 2052, 4128, 259, 656, 1027, 1281, 1282], [33, 640, 1280, 4126], [1028, 2112, 4097, 1284, 2114, 2120, 4129], [65, 130, 260, 73, 81, 642, 1089, 2178], [132, 513, 1088, 515, 529, 769, 2180], [2352, 66, 129, 133, 641, 1090], [9, 34, 80, 265, 521, 1104, 2057]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 3, 5, 9, 17, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4128, 35, 67, 73, 81, 131, 133, 145, 259, 261, 265, 515, 521, 529, 641, 642, 656, 769, 770, 776, 1027, 1029, 1041, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2113, 2114, 2120, 2177, 2178, 2180, 4126, 4129]
theorem Color01_0000_NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 132, 257, 258, 260, 264, 520, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 28, 73, 74, 88, 261, 262, 265, 266, 268, 659, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2180, 4101, 4102, 4105, 4106, 4108, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[132, 1280, 2050, 4097, 2114, 4129], [1192, 6, 65, 262, 2054, 4102], [20, 72, 73, 74, 2120, 4116], [7680, 5, 24, 66, 261], [2352, 1026, 13, 1090, 4101, 4105, 4108], [260, 1088, 2056, 659], [612, 257, 2176, 4104, 1281, 4106, 4120], [258, 2052, 88, 1282, 2053, 2180], [264, 1040, 2112, 4098, 265, 268, 776, 4130], [4544, 12, 33, 14, 28, 2060], [10, 1025, 4112, 266, 1029, 1089, 2058], [520, 1028, 2049, 4128, 1030, 1044, 1284, 2113], [9, 34, 80, 768, 4100, 1104, 2057]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 132, 257, 258, 260, 264, 520, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 28, 73, 74, 88, 261, 262, 265, 266, 268, 659, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2180, 4101, 4102, 4105, 4106, 4108, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 260, 528, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 28, 81, 82, 88, 133, 134, 145, 146, 148, 656, 779, 1029, 1030, 1041, 1042, 1044, 1089, 1090, 1104, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4101, 4102, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[20, 148, 779, 4116], [18, 1088, 2052, 146, 2053, 2060, 4114], [1192, 5, 2050, 21, 2114, 4101], [7680, 24, 34, 132, 133], [2352, 66, 129, 4100, 1090, 4108], [1040, 2049, 4104, 1042, 1044, 1104, 2177], [6, 640, 2112, 4097, 22, 1030, 2120, 4129], [72, 528, 1025, 134, 2054, 2178, 2180], [612, 130, 1280, 4112, 4113, 4120], [4544, 12, 33, 1026, 28], [17, 260, 2056, 4128, 81, 145, 1041], [80, 1028, 2176, 82, 88, 1029, 1284], [65, 144, 4098, 656, 1089, 2113, 4102, 4130]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 260, 528, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 28, 81, 82, 88, 133, 134, 145, 146, 148, 656, 779, 1029, 1030, 1041, 1042, 1044, 1089, 1090, 1104, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4101, 4102, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 72, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1028, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 28, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1107, 1284, 2053, 2054, 2057, 2058, 2060, 2120, 2177, 2178, 2180, 4101, 4102, 4105, 4106, 4108, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1280, 2049, 14, 656, 4102, 4106, 4108], [12, 34, 768, 13, 28, 2060, 4130], [1192, 5, 528, 261, 2053, 4101], [7680, 72, 132, 258, 133, 148], [2352, 6, 4104, 134, 4105], [24, 129, 260, 262, 641, 1284, 2177, 4120], [10, 2176, 4097, 266, 522, 2180, 4129], [257, 1028, 2050, 4112, 769, 2058, 2178], [20, 33, 514, 2056, 642, 770, 2120, 4116], [4544, 513, 2052, 2054], [264, 640, 4128, 268, 1107], [130, 520, 2112, 4100, 521, 536, 776], [612, 9, 144, 4098, 265, 2057]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 72, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1028, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 28, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1107, 1284, 2053, 2054, 2057, 2058, 2060, 2120, 2177, 2178, 2180, 4101, 4102, 4105, 4106, 4108, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 264, 513, 514, 520, 528, 640, 768, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 28, 73, 74, 81, 82, 88, 145, 146, 148, 521, 522, 529, 530, 536, 641, 642, 656, 776, 1104, 1287, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[72, 528, 4128, 656, 1287, 2120], [1192, 17, 66, 4100, 529, 2114], [2352, 9, 130, 73, 521, 4105], [4544, 24, 34, 25, 28, 536], [7680, 129, 26, 74, 82, 88], [612, 2050, 4112, 2178, 4113, 4120], [144, 520, 2112, 145, 146, 148, 776], [768, 1040, 2056, 1104, 2057, 2058, 2060], [12, 18, 1088, 2176, 4097, 530, 4129], [10, 20, 2049, 522, 2113, 2177, 4116], [513, 2052, 4098, 641, 4106, 4114, 4130], [65, 640, 4104, 81, 642, 4108], [33, 80, 132, 264, 514, 2180]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 264, 513, 514, 520, 528, 640, 768, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 28, 73, 74, 81, 82, 88, 145, 146, 148, 521, 522, 529, 530, 536, 641, 642, 656, 776, 1104, 1287, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 20, 24, 33, 34, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2052, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 28, 133, 134, 145, 146, 148, 261, 262, 268, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1041, 1042, 1044, 1104, 1281, 1282, 1284, 2123, 2180, 4101, 4102, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[528, 1028, 4128, 656, 1284, 2123], [612, 1280, 2176, 4112, 4113, 4114, 4120], [2352, 5, 514, 133, 1029, 4101], [4544, 24, 33, 1026, 28, 536], [7680, 144, 260, 261, 262, 268], [1192, 20, 768, 21, 22, 4116], [257, 640, 1040, 4098, 1044, 1104, 4130], [132, 264, 1088, 4097, 134, 148, 776, 2180, 4129], [6, 513, 529, 641, 769, 1030, 4102], [12, 18, 146, 530, 1042, 4108], [17, 258, 4100, 145, 770, 1282], [130, 1025, 2052, 4104, 642, 1041, 1281], [34, 80, 129, 520]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 20, 24, 33, 34, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2052, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 28, 133, 134, 145, 146, 148, 261, 262, 268, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1041, 1042, 1044, 1104, 1281, 1282, 1284, 2123, 2180, 4101, 4102, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 28, 73, 74, 81, 82, 88, 265, 266, 268, 521, 522, 529, 530, 536, 656, 769, 770, 776, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2120, 2183, 4105, 4106, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[80, 520, 4128, 776, 1104, 2183], [1192, 17, 258, 81, 529, 4113], [2352, 9, 66, 4100, 521, 1090], [4544, 24, 34, 25, 28, 536], [7680, 257, 26, 74, 82, 88], [612, 1026, 4104, 1282, 4105, 4120], [264, 528, 1088, 265, 266, 268, 656], [640, 1040, 2056, 1041, 1042, 1044, 2120], [10, 20, 1280, 2112, 4097, 522, 4129], [12, 18, 1025, 530, 1089, 1281, 4108], [513, 1028, 4098, 769, 4106, 4114, 4130], [65, 768, 4112, 73, 770, 4116], [33, 72, 144, 260, 514, 1284]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 28, 73, 74, 81, 82, 88, 265, 266, 268, 521, 522, 529, 530, 536, 656, 769, 770, 776, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2120, 2183, 4105, 4106, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 25, 26, 28, 73, 74, 81, 82, 88, 145, 146, 148, 265, 266, 268, 521, 522, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .split 25 (.leaf [[4544, 1040, 2056, 7], [612, 144, 258, 2049, 266, 1282], [10, 20, 257, 74, 148, 522, 1044, 2058, 4106], [12, 65, 514, 530, 642, 770, 1089, 2113, 4108], [72, 640, 1025, 4098, 1281, 2120, 4114, 4130], [130, 260, 1088, 4097, 146, 268, 2178, 4129], [18, 264, 2176, 4128, 82, 776, 1042, 2177, 2180], [2352, 129, 520, 1026, 4100, 1090], [1192, 768, 2050, 4112, 769, 2114, 4116], [7680, 66, 132, 25], [34, 80, 513, 2052, 641, 1104, 2060], [33, 528, 1028, 2112, 4104, 656, 1284], [1280]]) (.split 26 (.leaf [[4544, 1040, 2056, 7], [612, 144, 257, 2050, 265, 1281], [9, 20, 258, 73, 148, 521, 1044, 2057, 4105], [12, 66, 513, 529, 641, 769, 1090, 2114, 4108], [72, 640, 1026, 4097, 1282, 2120, 4113, 4129], [129, 260, 1088, 4098, 145, 268, 2177, 4130], [17, 264, 2176, 4128, 81, 776, 1041, 2178, 2180], [2352, 130, 520, 1025, 4100, 1089], [1192, 768, 2049, 4112, 770, 2113, 4116], [7680, 65, 132, 26], [33, 80, 514, 2052, 642, 1104, 2060], [34, 528, 1028, 2112, 4104, 656, 1284], [1280]]) (.leaf [[612, 257, 2050, 4112, 1281, 2058, 2178], [4544, 528, 2056, 7], [33, 72, 514, 1280, 4100, 530, 642, 2120], [9, 130, 1040, 73, 265, 521, 1044, 2057, 4105], [10, 2176, 4128, 81, 266, 522, 1041, 1089, 1104, 2180], [2352, 640, 1088, 4104, 641, 4106, 4108], [12, 18, 513, 82, 146, 769, 1042, 2060, 4114], [17, 66, 1028, 74, 145, 529, 1284, 2114, 4113], [144, 264, 1026, 2052, 4097, 656, 1090, 4129], [24, 258, 2049, 28, 88, 536, 1282, 2177, 4120], [1192, 20, 65, 768, 770, 2113, 4116], [7680, 34, 80, 129, 260, 268], [132, 520, 1025, 2112, 4098, 148, 776, 4130]]))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 9, 10, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 25, 26, 28, 73, 74, 81, 82, 88, 145, 146, 148, 265, 266, 268, 521, 522, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4105, 4106, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 11, 21, 22, 28, 81, 82, 88, 133, 134, 145, 146, 148, 261, 262, 268, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4101, 4102, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .split 21 (.leaf [[7680, 34, 80, 129, 264, 268], [12, 33, 514, 1040, 642, 770, 1104, 2060, 4108], [4544, 528, 2052, 11], [2352, 513, 1028, 4104, 641], [1192, 258, 2112, 21], [6, 1025, 88, 134, 536, 1281, 2054, 4102], [66, 132, 768, 4128, 769, 776, 1090, 2114], [260, 520, 1088, 4098, 1089, 4114, 4130], [72, 144, 1026, 4097, 656, 2120, 4129], [18, 2176, 82, 530, 1042, 2177, 2180], [640, 2049, 4112, 262, 1030, 1282, 1284, 2113], [612, 24, 257, 2050, 2178, 4120], [65, 130, 1280, 2056, 4100, 146]]) (.split 22 (.leaf [[34, 80, 264, 2049, 776, 1104, 2053, 2177, 4130], [132, 768, 1025, 4112, 770, 2180, 4120], [1192, 257, 2112, 22, 769], [7680, 5, 72], [2352, 66, 129, 4104, 133, 641, 1090], [24, 1026, 2176, 4097, 88, 536, 1282, 4101, 4129], [17, 1280, 2052, 4098, 81, 145, 529, 2060], [65, 144, 258, 520, 4100, 1089, 2113], [260, 514, 2056, 642, 1041, 2120, 4113], [612, 1040, 11], [640, 2050, 4128, 261, 656, 1029, 1281, 1284, 2114], [4544, 513, 1028], [12, 33, 130, 528, 1088, 268, 2178, 4108]]) (.leaf [[612, 129, 1026, 4104, 1042, 1282, 2177], [1192, 5, 18, 82, 261, 530, 2053, 4114], [520, 1040, 2050, 4097, 776, 1104, 2178, 4101, 4129], [7680, 72, 132, 258, 133, 148], [6, 33, 80, 1280, 88, 134, 2054, 4102], [17, 34, 264, 2052, 81, 529, 1041, 2180, 4113], [260, 513, 2112, 4112, 262, 641, 1284, 4120], [130, 257, 2056, 4128, 146, 769, 1281, 2060, 2120], [20, 65, 514, 28, 642, 770, 1044, 2113, 4116], [4544, 528, 1028, 2049, 536, 1030], [12, 66, 144, 145, 268, 656, 1090, 2114, 4108], [2352, 640, 1088, 4100, 11], [24, 768, 1025, 2176, 4098, 1029, 1089, 4130]]))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 12, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 11, 21, 22, 28, 81, 82, 88, 133, 134, 145, 146, 148, 261, 262, 268, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4101, 4102, 4108, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 19, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4101, 4102, 4105, 4106, 4108, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .split 13 (.leaf [[1192, 260, 2112, 19], [2352, 514, 1088, 4100, 522, 642, 1089], [258, 2049, 4112, 262, 266, 770, 1282, 2113, 2177], [10, 129, 1028, 74, 641, 1044, 1284, 2058, 4106], [144, 257, 2056, 4098, 656, 1281, 2120, 4102, 4130], [20, 66, 264, 513, 148, 1090, 2114, 4116], [6, 520, 4097, 134, 536, 776, 1030, 2054, 4129], [7680, 24, 65, 130], [4544, 528, 1026, 13], [612, 1025, 2050, 4104, 2178, 4120], [34, 132, 768, 1040, 769, 1104, 2180], [33, 72, 1280, 2176, 88], [80, 640, 2052, 4128]]) (.split 14 (.leaf [[1192, 260, 2112, 19], [2352, 513, 1088, 4100, 521, 641, 1090], [257, 2050, 4112, 261, 265, 769, 1281, 2114, 2178], [9, 130, 1028, 73, 642, 1044, 1284, 2057, 4105], [144, 258, 2056, 4097, 656, 1282, 2120, 4101, 4129], [20, 65, 264, 514, 148, 1089, 2113, 4116], [5, 520, 4098, 133, 536, 776, 1029, 2053, 4130], [7680, 24, 66, 129], [4544, 528, 1025, 14], [612, 1026, 2049, 4104, 2177, 4120], [33, 132, 768, 1040, 770, 1104, 2180], [34, 72, 1280, 2176, 88], [80, 640, 2052, 4128]]) (.split 261 (.leaf [[612, 264, 1040, 2049, 266, 2177], [9, 20, 258, 148, 521, 2057, 4105], [10, 33, 80, 132, 522, 2058, 4106], [6, 24, 1025, 88, 134, 4102], [2352, 72, 130, 4100, 73, 642], [12, 65, 768, 2176, 28, 2178, 4108], [1192, 514, 2112, 4112, 770, 2113, 4116], [640, 1280, 2056, 4128, 19, 2060, 2120], [528, 1026, 4097, 536, 656, 1030, 1090, 1282, 4129], [4544, 34, 513, 1028, 1044], [520, 1088, 2052, 4098, 776, 1089, 1104, 2180, 4130], [129, 2050, 4104, 641, 2054, 2114, 4120], [7680, 66, 144, 74, 261]]) (.leaf [[4544, 528, 1025, 2050, 1029, 2058], [612, 1026, 2049, 4104, 1282, 2177, 4120], [2352, 10, 129, 1028, 74, 522, 4106], [7680, 33, 132, 258, 148, 266], [12, 513, 1088, 28, 268, 641, 1090, 2060, 4108], [66, 144, 260, 520, 4097, 1284, 2114, 4129], [1192, 768, 2112, 4100, 19], [20, 514, 2056, 642, 770, 1044, 2057, 2120, 4116], [65, 640, 4098, 73, 656, 1089, 2113, 4102, 4130], [5, 24, 34, 1280, 88, 133, 536, 2053, 4101], [72, 130, 257, 2052, 4112, 769, 1281], [6, 9, 80, 134, 262, 521, 1030, 2054, 4105], [264, 1040, 2176, 4128, 265, 776, 1104, 2178, 2180]])))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 14, 19, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4101, 4102, 4105, 4106, 4108, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 3, 6, 10, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 22, 26, 35, 67, 74, 81, 82, 88, 131, 134, 145, 146, 148, 259, 262, 266, 515, 522, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1027, 1030, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2054, 2058, 2113, 2114, 2120, 2177, 2178, 2180, 4099, 4102, 4106, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .split 22 (.leaf [[34, 72, 129, 1280, 145, 641, 1284, 2177, 4130], [612, 144, 1025, 4098, 1281, 4106], [130, 768, 1040, 4128, 13, 1104, 2178], [7680, 3, 80, 132, 35, 88, 259], [520, 2052, 67, 131, 536, 776, 1027, 4099], [33, 66, 264, 640, 4112, 1090, 2114], [65, 258, 4104, 81, 770, 1089, 2113], [4544, 513, 1028, 2050, 2058], [528, 1026, 2056, 4097, 656, 1282, 2120, 4129], [2352, 514, 4100, 515, 522, 642], [24, 260, 1088, 2049, 2051, 4120], [1192, 257, 2112, 22, 769], [10, 17, 2176, 74, 266, 529, 1041, 2180, 4113]]) (.split 67 (.leaf [[2352, 514, 1025, 4100, 522, 642], [7680, 33, 80, 130, 88, 134], [1192, 768, 4112, 67, 4116], [4544, 18, 2049, 26, 530, 1042], [612, 24, 1026, 2176, 1282, 2177, 4120], [144, 1280, 2112, 4104, 146, 148, 656, 1281], [132, 1040, 4128, 266, 770, 776, 1041, 1104, 2180], [10, 17, 260, 145, 529, 1284, 2058, 4106], [6, 129, 520, 262, 536, 1030, 2054, 4102], [264, 513, 1088, 2052, 4098, 641, 4114, 4130], [528, 2050, 13, 2178], [72, 258, 640, 1028, 4097, 2120, 4113, 4129], [20, 34, 257, 2056, 769, 1044]]) (.split 26 (.leaf [[612, 144, 257, 2056, 4098], [4544, 514, 1040, 2052, 1041], [3, 1028, 2112, 35, 131, 259, 515, 1044, 2120, 4099], [80, 2049, 4100, 1104, 2051, 2177], [2352, 640, 1088, 13, 642], [72, 258, 2176, 4097, 262, 770, 1282, 4113, 4129], [6, 17, 264, 81, 134, 529, 1030, 2054, 4102], [130, 520, 1025, 4112, 1089, 1281, 2178, 4116], [132, 768, 1026, 4128, 148, 776, 1027, 1090, 2180], [7680, 33, 26], [66, 129, 1280, 4104, 145, 641, 1284, 2114], [1192, 20, 513, 2050, 769], [34, 65, 260, 528, 656, 2113, 4130]]) (.split 131 (.leaf [[612, 1040, 4104, 131], [4544, 528, 1025, 2050, 2054, 2058], [17, 264, 1026, 2052, 529, 1090, 2180, 4113], [7680, 6, 72, 144, 262], [2352, 514, 1088, 13], [24, 513, 1280, 2176, 88, 1282, 1284, 4120], [1192, 258, 2049, 4112, 770], [80, 768, 4098, 769, 1104, 4102, 4106, 4130], [1028, 2112, 4097, 536, 656, 1030, 4129], [18, 33, 260, 2056, 530, 1042, 2120, 4114], [20, 34, 65, 520, 148, 776, 1044, 2113, 4116], [10, 132, 4128, 81, 266, 522, 1041, 1089], [66, 257, 640, 4100, 74, 82, 1281, 2114]]) (.split 515 (.leaf [[612, 1025, 2176, 4112, 1281, 2178], [20, 66, 257, 640, 74, 1090, 2114, 4116], [1192, 17, 81, 262, 2054, 4113], [7680, 34, 72, 144, 145, 148], [2352, 1088, 4104, 515], [24, 130, 260, 2049, 88, 536, 1284, 4120], [6, 264, 2112, 134, 776, 1030, 2113, 4102], [10, 65, 528, 1280, 4100, 656, 2058], [132, 1026, 2056, 4097, 1042, 1282, 2120, 4129], [4544, 33, 520, 1040, 2050, 1044], [258, 2052, 4128, 266, 1041, 1089, 1104, 2180], [80, 129, 1028, 4098, 2177, 4106, 4130], [18, 768, 13, 82, 146, 4114]]) (.split 1027 (.leaf [[612, 2176, 4112, 2178, 4113, 4120], [20, 65, 266, 522, 770, 776, 1044, 2113, 4116], [6, 17, 4104, 81, 134, 262, 529, 2054], [7680, 66, 144, 264, 145], [2352, 72, 640, 4098, 641, 4102], [24, 34, 129, 260, 88, 536, 1284, 4130], [1192, 18, 257, 2052, 82, 769, 4114], [10, 132, 513, 1280, 74, 148, 2180, 4106], [528, 2112, 4100, 656, 1027, 2120], [4544, 33, 514, 1028, 2056, 530], [130, 1088, 13, 146, 642], [80, 258, 520, 2049, 4128, 1104, 2177], [768, 1040, 2050, 4097, 2058, 2114, 4129]]) (.leaf [[768, 1040, 2050, 4097, 776, 1044, 1104, 2178, 4129], [2352, 129, 520, 1026, 4100, 1090], [65, 514, 2052, 4104, 81, 770, 1089, 2180], [3, 132, 528, 1088, 35, 259, 536, 2051, 4099], [1192, 66, 257, 4112, 769, 2114, 4116], [10, 17, 260, 74, 145, 522, 1041, 2058, 4113], [4544, 34, 513, 1028, 2056, 529], [612, 24, 258, 2049, 1282, 2177, 4120], [18, 2176, 13, 82, 530, 1042, 4114], [6, 80, 640, 88, 262, 641, 1030, 2054, 4102], [7680, 20, 33, 264, 148, 266], [72, 130, 1025, 4128, 134, 146, 642, 1281, 2120], [144, 1280, 2112, 4098, 656, 1284, 2113, 4106, 4130]]))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 3, 6, 10, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 13, 22, 26, 35, 67, 74, 81, 82, 88, 131, 134, 145, 146, 148, 259, 262, 266, 515, 522, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1027, 1030, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2054, 2058, 2113, 2114, 2120, 2177, 2178, 2180, 4099, 4102, 4106, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 35, 67, 73, 74, 81, 88, 131, 133, 145, 259, 261, 265, 266, 268, 515, 521, 522, 529, 536, 641, 642, 656, 769, 770, 776, 1027, 1029, 1041, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4099, 4101, 4105, 4106, 4108, 4113, 4120, 4129, 4130]
private def act01NNNNNNNNNNNNNNNNNNNNNNNYY : List Nat := [612, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 17, 24, 33, 34, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 67, 88, 133, 145, 261, 265, 266, 268, 521, 522, 529, 536, 641, 642, 656, 769, 770, 776, 1029, 1041, 1104, 1281, 1282, 1284, 2053, 2057, 2058, 2060, 2120, 2177, 2178, 2180, 4101, 4105, 4106, 4108, 4113, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNNNNNNNYY : EFLTwoFivesTwoQuads.Tree := .leaf [[1192, 513, 2050, 4100, 529, 769], [7680, 34, 72, 257, 88, 261], [2352, 640, 4104, 67, 4108], [4544, 9, 1026, 25, 521, 2057], [612, 24, 1280, 2049, 1282, 2177, 4120], [264, 1088, 2176, 4112, 265, 268, 776, 2178], [260, 2056, 4128, 145, 641, 656, 1284, 2058, 2120], [10, 17, 132, 266, 522, 1041, 2180, 4113], [5, 258, 528, 133, 536, 1029, 2053, 4101], [144, 514, 1028, 2112, 4097, 770, 4105, 4129], [520, 1025, 22, 1281], [80, 129, 768, 2052, 4098, 1104, 4106, 4130], [12, 33, 130, 1040, 642, 2060]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNNNNNNNYY : fastAccepted act01NNNNNNNNNNNNNNNNNNNNNNNYY tree01NNNNNNNNNNNNNNNNNNNNNNNYY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNNNNNNNYY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act01NNNNNNNNNNNNNNNNNNNNNNNYY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNNNNNNNYY act01NNNNNNNNNNNNNNNNNNNNNNNYY cover pass01NNNNNNNNNNNNNNNNNNNNNNNYY

private def act01NNNNNNNNNNNNNNNNNNNNNNNYN : List Nat := [612, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 35, 73, 74, 81, 88, 131, 133, 145, 259, 261, 265, 266, 268, 515, 521, 522, 529, 536, 641, 642, 656, 769, 770, 776, 1027, 1029, 1041, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4099, 4101, 4105, 4106, 4108, 4113, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNNNNNNNYN : EFLTwoFivesTwoQuads.Tree := .split 25 (.leaf [[612, 1040, 4104, 131, 2051, 2177], [10, 1025, 522, 1029, 1089, 1281, 2058, 4106], [514, 1028, 2056, 4128, 642, 2120], [7680, 80, 129, 264, 133, 266], [2352, 5, 66, 640, 74, 1090, 4101], [3, 72, 132, 35, 259, 515, 1027, 2180, 4099], [1192, 257, 2112, 4098, 261, 769], [33, 130, 520, 1088, 4100, 1104, 2178], [768, 2176, 4097, 22, 776, 4129], [260, 513, 2050, 4112, 268, 641, 1284, 2114], [12, 65, 144, 258, 770, 1282, 2060, 4108], [4544, 1026, 2052, 25], [34, 528, 1280, 2049, 656, 2053, 2113, 4130]]) (.split 259 (.leaf [[7680, 24, 132, 259], [12, 66, 129, 528, 268, 1090, 2177, 4108], [5, 10, 1040, 74, 133, 522, 2058, 4101], [144, 1028, 2112, 4128, 1029, 2114, 2120], [17, 34, 2056, 81, 145, 529, 1041, 2060, 4113], [65, 260, 520, 2176, 4098, 536, 1089, 4130], [1192, 514, 2049, 4112, 2053, 2113], [9, 640, 1280, 73, 642, 656, 1284, 2057, 4105], [72, 768, 1026, 2052, 4097, 88, 2180, 4129], [4544, 513, 22, 521], [33, 80, 130, 264, 4100, 776, 1104, 2178], [612, 1025, 2050, 4120], [2352, 1088, 4104, 641, 4106]]) (.split 515 (.leaf [[612, 1280, 2050, 4112, 1281, 2178, 4120], [144, 4128, 656, 1029, 1284, 2058, 2114, 2120], [10, 17, 2052, 74, 145, 266, 1041, 4106], [7680, 24, 34, 129, 88, 133], [130, 257, 520, 2112, 4100, 536], [65, 260, 4098, 73, 81, 1089, 2113, 4130], [1192, 5, 528, 261, 2053, 4101], [9, 132, 1088, 265, 1090, 1104, 2057, 4105], [72, 768, 1026, 2176, 4097, 2180, 4113, 4129], [4544, 1025, 2056, 22], [12, 33, 80, 258, 640, 1282, 2060, 4108], [2352, 1028, 4104, 515], [66, 264, 1040, 2049, 268, 776, 2177]]) (.split 2051 (.leaf [[7680, 24, 65, 130], [9, 144, 1280, 73, 521, 1282, 1284, 4105], [80, 264, 2176, 4128, 265, 266, 776, 1104], [5, 34, 528, 2112, 133, 261, 1029, 2120, 4101], [4544, 520, 1028, 536, 2051], [612, 129, 1026, 4112, 4120], [1192, 258, 513, 4100, 529], [72, 257, 2052, 4098, 88, 769, 1281, 2180, 4130], [66, 260, 74, 145, 641, 656, 1090], [768, 1088, 2056, 4097, 22, 4129], [12, 17, 640, 81, 268, 1041, 2060, 4113], [2352, 10, 132, 1025, 522, 1089, 4106], [33, 514, 1040, 4104, 642, 770, 4108]]) (.split 4105 (.leaf [[612, 24, 257, 2050, 1281, 2178], [33, 640, 1026, 2056, 656, 1090, 1282], [520, 1280, 2049, 4128, 22, 2113, 2177], [7680, 3, 80, 264, 35, 131, 268], [34, 72, 768, 2176, 88, 769, 2180, 4130], [2352, 65, 130, 4100, 642, 1089], [1192, 17, 260, 4098, 81, 529], [132, 258, 513, 2112, 4112, 2120], [514, 1040, 2052, 1104, 4105], [4544, 12, 1025, 1027, 1041, 2060], [5, 66, 528, 133, 261, 536, 1029, 2114], [144, 1088, 266, 522, 770, 776, 2053], [10, 129, 1028, 74, 145, 641, 1284, 2058]]) (.split 73 (.leaf [[7680, 24, 34, 257, 261], [1192, 66, 513, 4100, 529, 769, 2114], [4544, 520, 1026, 2049, 536, 2053], [2352, 130, 1028, 73, 642], [612, 1025, 2050, 4112, 1281, 2058, 2178], [264, 1088, 2176, 4097, 22, 776, 4129], [3, 12, 528, 35, 131, 268, 1027, 2060, 4099], [5, 80, 258, 133, 266, 770, 1029, 4101], [129, 4104, 641, 1090, 1282, 2177, 4108, 4120], [17, 132, 514, 2112, 522, 1041, 4113], [144, 1280, 2056, 4128, 145, 656, 1284, 4130], [33, 260, 640, 1040, 4098, 1104, 4106], [10, 768, 2052, 2180]]) (.split 131 (.leaf [[17, 132, 258, 81, 770, 1041], [9, 1280, 22, 521, 2057], [10, 80, 2052, 266, 522, 1104, 2053, 2180, 4106], [2352, 5, 514, 1088, 4104], [12, 34, 768, 1040, 2049, 2113, 4108], [520, 1026, 2176, 4097, 1090, 1282, 4101, 4113, 4129], [612, 144, 257, 4098, 265], [640, 1025, 4128, 656, 1029, 1281, 2120, 4130], [24, 1028, 2112, 131, 536, 1284, 4120], [4544, 33, 528, 2056, 2058, 2060], [65, 264, 2050, 4112, 268, 776, 1089], [7680, 72, 260, 74, 88, 261], [1192, 66, 513, 4100, 529, 769, 2114]]) (.leaf [[17, 34, 768, 2052, 81, 145, 1041, 4113], [264, 528, 1025, 2176, 4098, 1089, 2180, 4130], [640, 4128, 74, 261, 656, 1029, 1281, 1284, 2058, 2114, 2120], [7680, 33, 72, 130, 260, 88], [2352, 5, 66, 4104, 133], [612, 24, 129, 1026, 1282, 2177, 4120], [80, 514, 1280, 2056, 4097, 642, 4101, 4129], [1192, 258, 2049, 4112, 770, 2053, 2113], [257, 1040, 2050, 4100, 265, 769, 1104, 2178], [12, 513, 1088, 268, 529, 641, 1090, 2060, 4108], [10, 65, 144, 1028, 266, 522, 4106], [3, 132, 520, 2112, 35, 536, 776, 1027, 4099], [4544, 9, 22, 521, 2057]])))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNNNNNNNYN : fastAccepted act01NNNNNNNNNNNNNNNNNNNNNNNYN tree01NNNNNNNNNNNNNNNNNNNNNNNYN = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNNNNNNNYN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act01NNNNNNNNNNNNNNNNNNNNNNNYN) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNNNNNNNYN act01NNNNNNNNNNNNNNNNNNNNNNNYN cover pass01NNNNNNNNNNNNNNNNNNNNNNNYN

private theorem paint01NNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F := by
  apply colorSplit lin 67 cover
  · have h : Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal.filter (keepWith 13 67) = act01NNNNNNNNNNNNNNNNNNNNNNNYY := by decide +kernel
    rw [h]
    exact paint01NNNNNNNNNNNNNNNNNNNNNNNYY F lin
  · have h : Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal.filter (fun y => y != 67) = act01NNNNNNNNNNNNNNNNNNNNNNNYN := by decide +kernel
    rw [h]
    exact paint01NNNNNNNNNNNNNNNNNNNNNNNYN F lin


def Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 35, 67, 73, 74, 81, 88, 131, 133, 145, 259, 261, 265, 266, 268, 515, 521, 522, 529, 536, 641, 642, 656, 769, 770, 776, 1027, 1029, 1041, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4099, 4101, 4105, 4106, 4108, 4113, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 3, 5, 6, 10, 12, 18, 20, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 14, 25, 35, 67, 74, 82, 131, 133, 134, 146, 148, 259, 261, 262, 266, 268, 515, 522, 530, 641, 642, 656, 769, 770, 776, 1027, 1029, 1030, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2053, 2054, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4099, 4101, 4102, 4106, 4108, 4114, 4116, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .split 131 (.leaf [[612, 258, 2049, 4112, 266], [6, 528, 1025, 14, 656, 1089, 1281, 2054, 4102], [10, 20, 257, 4128, 74, 148, 522, 2058], [7680, 66, 132, 25], [4544, 12, 34, 513, 1040, 2060], [18, 33, 1280, 2176, 4104, 82, 530, 4108], [768, 1088, 2052, 4098, 769, 2180, 4106, 4114, 4130], [5, 520, 1026, 261, 1042, 1090, 2053, 4101], [80, 260, 640, 2050, 268, 1104], [1192, 65, 514, 4100, 770, 2113, 4116], [264, 2112, 776, 1029, 1044, 2114], [2352, 72, 1028, 131], [144, 2056, 4097, 262, 1030, 1282, 1284, 2120, 4129]]) (.split 14 (.leaf [[612, 3, 144, 259, 1027, 2051, 4099], [130, 260, 2049, 4104, 146, 642, 1284, 2113], [513, 1280, 2112, 4112, 515, 2120, 4116], [5, 80, 258, 133, 770, 1282, 2053, 4101], [1026, 2176, 4100, 25, 1090], [4544, 33, 514, 1040, 1044], [2352, 65, 640, 14], [257, 1088, 2050, 4128, 261, 769, 1104, 2178], [18, 520, 2052, 4097, 82, 776, 1042, 2180, 4129], [1192, 20, 66, 768, 67, 2114], [129, 264, 1028, 4098, 641, 2177, 4114, 4130], [7680, 34, 72, 132, 35, 148], [528, 1025, 2056, 530, 656, 1029, 1089, 1281]]) (.split 259 (.leaf [[612, 18, 2049, 4104, 146, 1042], [65, 144, 520, 4098, 148, 2113, 4130], [5, 66, 768, 4128, 82, 133, 776, 1090, 2114], [7680, 34, 132, 25], [72, 129, 260, 4112, 641, 1284, 2120, 4114], [2352, 6, 513, 134, 1030, 4102], [514, 1025, 2056, 4100, 530, 1089], [80, 640, 1280, 2052, 2053, 2054, 2060], [12, 33, 528, 1026, 2112, 268, 656, 4108], [4544, 1028, 2050, 1029, 1044, 2058], [130, 264, 1088, 4097, 642, 1104, 2178, 4101, 4129], [10, 1040, 2176, 74, 522, 2177, 2180, 4106], [1192, 20, 259, 4116]]) (.split 1027 (.leaf [[612, 258, 1040, 2176, 4104, 2177], [1192, 6, 65, 4112, 262, 2054], [640, 1028, 2050, 4128, 25, 1284, 2114], [7680, 18, 260, 82, 146, 261, 268], [2352, 66, 129, 133, 641], [264, 2049, 776, 2113, 4102, 4114, 4116], [132, 257, 520, 1088, 4098, 148, 4130], [34, 80, 513, 2052, 769, 1104, 2060, 2180], [72, 130, 528, 1280, 4097, 134, 2178, 4129], [4544, 20, 33, 522, 1044, 2058], [12, 768, 2112, 1027, 4108], [5, 10, 144, 74, 266, 656, 2053, 4106], [514, 2056, 4100, 530, 642, 770, 2120, 4101]]) (.split 2051 (.leaf [[612, 129, 258, 4112, 266, 1282], [6, 72, 640, 262, 641, 656, 1030, 2120, 4102], [132, 528, 1088, 4128, 133, 2180, 4130], [7680, 5, 66, 144, 264], [4544, 1028, 1044, 2051], [65, 768, 2176, 4100, 770, 1089, 4108, 4116], [1192, 80, 513, 2052, 4098, 769], [34, 520, 1040, 4097, 776, 1104, 4101], [130, 1280, 2112, 25, 134, 642], [12, 33, 1026, 268, 1042, 1090, 2060, 4129], [18, 260, 2056, 82, 146, 261, 530, 1284, 4114], [2352, 10, 1025, 74, 522, 1029, 4106], [20, 257, 514, 4104, 148, 1281]]) (.split 4102 (.leaf [[612, 130, 1025, 4104, 146, 1281, 2178], [5, 18, 82, 261, 530, 1042, 2053], [66, 1280, 2052, 4128, 25, 2180], [7680, 3, 144, 264, 35, 67], [2352, 72, 74, 133, 1029], [65, 520, 2176, 776, 1089, 4102], [1192, 20, 768, 2050, 769, 2114], [514, 1028, 2112, 4097, 642, 770, 1044, 2120, 4129], [80, 129, 258, 266, 641, 1104, 2177], [4544, 513, 1040, 2056, 515, 2060], [12, 33, 640, 1026, 4112, 1090, 1282], [34, 260, 528, 2049, 268, 656, 1284, 2113], [10, 132, 257, 1088, 148, 522, 2058]]) (.leaf [[612, 258, 2049, 4112, 1282, 2177], [65, 640, 1028, 4104, 67, 656, 1284, 2113], [18, 257, 2052, 82, 769, 1281, 2060, 2180, 4114], [7680, 6, 25, 134, 262], [10, 20, 33, 74, 148, 266, 522, 1044, 2058, 4116], [528, 1025, 2176, 4098, 1029, 1089, 4106, 4130], [3, 72, 132, 768, 1040, 35, 2120, 4099], [144, 520, 1280, 2050, 4097, 2054, 2114, 4129], [5, 34, 80, 264, 133, 776, 1104, 2053, 4101], [4544, 513, 1026, 2056, 1030, 1042], [2352, 12, 66, 129, 641, 1090, 4108], [1192, 514, 2112, 4100, 515, 530, 770], [130, 260, 1088, 4128, 146, 261, 268, 642, 2178]]))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 3, 5, 6, 10, 12, 18, 20, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 14, 25, 35, 67, 74, 82, 131, 133, 134, 146, 148, 259, 261, 262, 266, 268, 515, 522, 530, 641, 642, 656, 769, 770, 776, 1027, 1029, 1030, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2053, 2054, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4099, 4101, 4102, 4106, 4108, 4114, 4116, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [612, 1192, 2352, 4544, 7680, 3, 5, 9, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 14, 21, 35, 67, 73, 81, 82, 88, 131, 133, 145, 146, 148, 259, 261, 265, 515, 521, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1027, 1029, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2113, 2114, 2120, 2177, 2178, 2180, 4099, 4101, 4105, 4113, 4114, 4116, 4120, 4129, 4130]
private def tree01NNNNNNNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .split 67 (.leaf [[612, 257, 2050, 4104, 1281, 2178, 4120], [4544, 5, 528, 530, 536, 1029, 2053], [24, 260, 1026, 2176, 4128, 261], [7680, 80, 129, 258, 133], [9, 132, 1088, 265, 521, 2180, 4114, 4130], [20, 514, 2049, 770, 1044, 2057, 2177, 4116], [144, 264, 1025, 2112, 4098, 148, 656], [33, 72, 640, 1280, 88, 1282, 1284, 4129], [1192, 768, 2052, 4112, 67], [513, 1040, 14, 641, 769, 1104], [18, 520, 4100, 146, 776, 1042, 4101], [2352, 130, 1028, 4097, 642, 4105], [17, 34, 2056, 21, 145, 529, 1041, 2120, 4113]]) (.split 21 (.leaf [[612, 2056, 131, 259, 1027, 4099], [24, 129, 258, 4128, 88, 536, 1282, 2177], [4544, 3, 1040, 35, 515, 2051], [7680, 80, 257, 14], [2352, 9, 640, 1026, 73, 4105], [33, 520, 1088, 2176, 1090, 1104, 4129], [72, 514, 21, 642, 770, 2120], [130, 1025, 4104, 146, 1089, 1281, 2178], [1192, 66, 768, 2052, 4097, 82], [260, 513, 2050, 4112, 641, 1284, 2114, 4120], [18, 65, 132, 264, 530, 1042, 2180, 4114], [144, 1028, 2112, 4098, 265, 521, 769, 776, 4130], [34, 528, 1280, 2049, 4100, 656, 2057, 2113]]) (.split 131 (.leaf [[612, 257, 265, 1281, 4114], [768, 1040, 2049, 4098, 1044, 2057, 2113, 4130], [17, 14, 81, 529, 1041, 4113], [7680, 65, 144, 258, 148], [264, 1088, 2050, 4100, 776, 4116], [24, 34, 1025, 2176, 536, 1029, 1089, 4120], [1192, 5, 514, 770, 2053, 4101], [520, 1028, 2112, 4112, 131, 1284], [20, 72, 640, 1280, 4097, 1282, 2120, 4129], [4544, 18, 33, 2056, 530, 1042], [80, 513, 2052, 4128, 82, 88, 769, 1104, 2180], [2352, 9, 132, 1026, 73, 521, 4105], [66, 260, 528, 4104, 261, 656, 1090, 2114]]) (.split 515 (.leaf [[612, 1280, 2056, 146, 1281, 4114], [144, 264, 1025, 2112, 4098, 656, 1029, 4130], [768, 1040, 2049, 4128, 1042, 2057, 2113, 2177], [260, 528, 1088, 2176, 4097, 2178, 4105, 4129], [17, 34, 72, 1028, 145, 1284, 2120, 4113], [24, 33, 132, 1026, 88, 536, 1282, 2180, 4120], [1192, 5, 18, 82, 261, 2053, 4101], [9, 20, 2050, 73, 148, 265, 1044, 4116], [2352, 65, 130, 4100], [4544, 515], [258, 640, 2052, 4104, 81, 1041, 1089, 1104], [7680, 80, 257, 14], [66, 129, 520, 4112, 133, 776, 1090, 2114]]) (.split 1027 (.leaf [[612, 9, 4112, 265, 2057, 4114], [264, 640, 2112, 4100, 1027, 4116], [768, 1040, 2049, 4098, 776, 2053, 2113, 2177], [7680, 5, 18, 146, 261], [34, 144, 257, 2056, 148, 769, 2120, 4130], [24, 260, 2176, 88, 536, 1284, 2178, 4120], [66, 129, 1280, 4104, 82, 133, 641, 2114], [80, 132, 258, 513, 4128, 521, 1104, 2180], [528, 1088, 4097, 530, 656, 4101, 4105, 4129], [4544, 20, 33, 520, 2050, 1044], [1192, 65, 514, 2052, 81, 770], [2352, 72, 130, 1028, 73, 642], [17, 14, 145, 529, 4113]]) (.leaf [[80, 129, 514, 1280, 4104, 1284, 2177], [9, 20, 1026, 148, 265, 521, 1090, 2057, 4105], [17, 34, 264, 2052, 81, 145, 529, 1041, 4113], [7680, 3, 72, 132, 35, 88, 259], [2352, 513, 1088, 14, 641], [4544, 520, 1028, 2049, 1044, 2051], [1192, 257, 2050, 4112, 769, 2114, 4116], [18, 33, 260, 2056, 82, 146, 530, 1042, 4114], [144, 258, 2112, 4097, 770, 1282, 2120, 4101, 4129], [5, 66, 528, 4128, 133, 261, 536, 1029, 2053], [612, 24, 130, 1025, 1281, 2178, 4120], [768, 1040, 2176, 4098, 776, 1104, 2180, 4099, 4130], [65, 640, 4100, 73, 642, 656, 1089, 2113]])))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass01NNNNNNNNNNNNNNNNNNNNNNNNNY : fastAccepted Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNNYActiveInternal tree01NNNNNNNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint01NNNNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree01NNNNNNNNNNNNNNNNNNNNNNNNNY Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass01NNNNNNNNNNNNNNNNNNNNNNNNNY


def Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [612, 1192, 2352, 4544, 7680, 3, 5, 9, 17, 18, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 14, 21, 35, 67, 73, 81, 82, 88, 131, 133, 145, 146, 148, 259, 261, 265, 515, 521, 529, 530, 536, 641, 642, 656, 769, 770, 776, 1027, 1029, 1041, 1042, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2113, 2114, 2120, 2177, 2178, 2180, 4099, 4101, 4105, 4113, 4114, 4116, 4120, 4129, 4130]
theorem Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color01_0000_NNNNNNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint01NNNNNNNNNNNNNNNNNNNNNNNNNY F lin cover

end EFLFiveAnchors
