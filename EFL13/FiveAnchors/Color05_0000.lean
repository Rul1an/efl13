module
public import EFL13.SixAnchors.ColorFast
public import EFL13.FiveAnchors.Data05
@[expose] public section

namespace EFLFiveAnchors
open EFLTree
open EFLSixAnchors
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def Color05_0000_YActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 20, 33, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 133, 148, 261, 268, 603, 644, 772, 1029, 1044, 1092, 1281, 1282, 1284, 2053, 2060, 2116, 2177, 2178, 2180]
private def tree05Y : EFLTwoFivesTwoQuads.Tree := .leaf [[1280, 2052, 603, 2180], [4134, 264, 1040, 2049, 2177], [1192, 5, 768, 4112, 2053], [2352, 130, 1028, 4104, 1029, 1092], [4544, 20, 33, 2056, 1044], [7680, 96, 132, 258, 133, 148], [516, 1026, 2112, 4097, 644, 1282], [260, 2176, 261, 268, 772, 1284, 2178], [12, 129, 544, 1088, 2060], [68, 144, 1025, 1281, 2116], [257, 640, 2050], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05Y : fastAccepted Color05_0000_YActiveInternal tree05Y = true := by decide +kernel
private theorem paint05Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_YActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05Y Color05_0000_YActiveInternal cover pass05Y


def Color05_0000_YActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 20, 33, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 133, 148, 261, 268, 603, 644, 772, 1029, 1044, 1092, 1281, 1282, 1284, 2053, 2060, 2116, 2177, 2178, 2180]
theorem Color05_0000_Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_YActive) : Colourable 13 13 F :=
  paint05Y F lin cover

private def Color05_0000_NYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 18, 33, 66, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 131, 146, 259, 266, 605, 642, 770, 1027, 1042, 1090, 1281, 1282, 1284, 2051, 2058, 2114, 2177, 2178, 2180]
private def tree05NY : EFLTwoFivesTwoQuads.Tree := .leaf [[1280, 2050, 605, 2178], [4134, 264, 1040, 2049, 2177], [1192, 3, 768, 4112, 2051], [2352, 132, 1026, 4104, 1027, 1090], [4544, 18, 33, 2056, 1042], [7680, 96, 130, 260, 131, 146], [514, 1028, 2112, 4097, 642, 1284], [258, 2176, 259, 266, 770, 1282, 2180], [10, 129, 544, 1088, 2058], [66, 144, 1025, 1281, 2114], [257, 640, 2052], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NY : fastAccepted Color05_0000_NYActiveInternal tree05NY = true := by decide +kernel
private theorem paint05NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NY Color05_0000_NYActiveInternal cover pass05NY


def Color05_0000_NYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 18, 33, 66, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 131, 146, 259, 266, 605, 642, 770, 1027, 1042, 1090, 1281, 1282, 1284, 2051, 2058, 2114, 2177, 2178, 2180]
theorem Color05_0000_NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NYActive) : Colourable 13 13 F :=
  paint05NY F lin cover

private def Color05_0000_NNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 20, 33, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 91, 133, 148, 261, 268, 517, 524, 532, 545, 580, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1044, 1092, 1281, 1282, 1284, 2053, 2060, 2116, 2177, 2178, 2180]
private def tree05NNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 1280, 2056, 641, 656], [5, 144, 544, 2050, 261, 608, 1029], [260, 528, 1088, 2176, 268, 2177], [7680, 129, 264, 133], [2352, 12, 514, 1025, 642], [20, 96, 768, 4097, 148, 770, 776], [1192, 2049, 532, 580, 772], [132, 257, 576, 4112, 1281, 2180], [130, 513, 1028, 4104, 545, 769, 1044, 1092, 2178], [4544, 1026, 2052, 2053, 2060], [33, 68, 520, 1282, 2116], [258, 516, 1040, 2112, 517, 524, 644], [640, 91, 1284]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNY : fastAccepted Color05_0000_NNYActiveInternal tree05NNY = true := by decide +kernel
private theorem paint05NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNY Color05_0000_NNYActiveInternal cover pass05NNY


def Color05_0000_NNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 20, 33, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 91, 133, 148, 261, 268, 517, 524, 532, 545, 580, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1044, 1092, 1281, 1282, 1284, 2053, 2060, 2116, 2177, 2178, 2180]
theorem Color05_0000_NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNYActive) : Colourable 13 13 F :=
  paint05NNY F lin cover

private def Color05_0000_NNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 18, 33, 66, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 93, 131, 146, 259, 266, 515, 522, 530, 545, 578, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1090, 1281, 1282, 1284, 2051, 2058, 2114, 2177, 2178, 2180]
private def tree05NNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[96, 257, 514, 522, 530, 642], [260, 4097, 146, 772, 1284, 2178], [258, 528, 1088, 2052, 259, 266, 656], [2352, 3, 516, 131, 1027], [7680, 130, 93], [768, 1026, 2049, 776, 2177], [1192, 4112, 515, 578, 770], [10, 576, 1280, 2176, 608, 1281, 2180], [66, 144, 513, 1028, 4104, 545, 769], [4544, 18, 544, 1025, 2056], [33, 132, 520, 1042, 1090, 1282], [640, 1040, 2050, 644, 2051, 2058, 2114], [4134, 129, 264, 2112, 641]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNY : fastAccepted Color05_0000_NNNYActiveInternal tree05NNNY = true := by decide +kernel
private theorem paint05NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNY Color05_0000_NNNYActiveInternal cover pass05NNNY


def Color05_0000_NNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 18, 33, 66, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 93, 131, 146, 259, 266, 515, 522, 530, 545, 578, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1090, 1281, 1282, 1284, 2051, 2058, 2114, 2177, 2178, 2180]
theorem Color05_0000_NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNYActive) : Colourable 13 13 F :=
  paint05NNNY F lin cover

private def Color05_0000_NNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 20, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 516, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 69, 76, 84, 97, 133, 148, 261, 268, 539, 580, 608, 644, 772, 1029, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180]
private def tree05NNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 72, 129, 1040, 2177], [12, 65, 768, 1026, 97, 2113], [260, 1088, 2050, 261, 268, 772, 2178], [7680, 68, 258, 69, 76, 84], [2352, 130, 1029, 1089, 1092], [80, 264, 516, 4097, 644, 1104], [1192, 257, 4112, 580, 2116], [5, 144, 576, 1280, 4104, 608, 1282, 2053], [96, 1028, 2176, 539, 1284], [4544, 2049, 1044], [33, 66, 2052, 1090, 2060, 2180], [132, 544, 2056, 133, 148, 2120], [20, 640, 1025, 2112, 1281, 2114]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNY : fastAccepted Color05_0000_NNNNYActiveInternal tree05NNNNY = true := by decide +kernel
private theorem paint05NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNY Color05_0000_NNNNYActiveInternal cover pass05NNNNY


def Color05_0000_NNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 20, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 516, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 69, 76, 84, 97, 133, 148, 261, 268, 539, 580, 608, 644, 772, 1029, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180]
theorem Color05_0000_NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNYActive) : Colourable 13 13 F :=
  paint05NNNNY F lin cover

private def Color05_0000_NNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 18, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 67, 74, 82, 97, 131, 146, 259, 266, 541, 578, 608, 642, 770, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2058, 2113, 2114, 2116, 2120, 2177, 2178, 2180]
private def tree05NNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 129, 264, 1040, 2177], [10, 65, 144, 768, 1089, 2113], [3, 1088, 131, 259, 1092, 2051], [7680, 96, 258, 266], [2352, 72, 514, 1025, 642], [80, 260, 2056, 4097, 1104, 2058], [1192, 2049, 4112, 578, 770], [68, 130, 544, 1280, 146, 2178], [18, 33, 1028, 2176, 4104, 97, 1284], [4544, 2050, 541], [66, 2052, 67, 74, 82, 1090], [132, 576, 1026, 608, 1027, 1042, 1282, 2180], [257, 640, 2112, 1281, 2114, 2116, 2120]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNY : fastAccepted Color05_0000_NNNNNYActiveInternal tree05NNNNNY = true := by decide +kernel
private theorem paint05NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNY Color05_0000_NNNNNYActiveInternal cover pass05NNNNNY


def Color05_0000_NNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 18, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 67, 74, 82, 97, 131, 146, 259, 266, 541, 578, 608, 642, 770, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2058, 2113, 2114, 2116, 2120, 2177, 2178, 2180]
theorem Color05_0000_NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNY F lin cover

private def Color05_0000_NNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 68, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 516, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 28, 84, 133, 145, 146, 148, 261, 268, 532, 587, 644, 656, 772, 1029, 1041, 1042, 1044, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2116, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 24, 129, 1280, 2177], [20, 257, 2050, 28, 84, 532, 1044], [768, 1088, 21, 133, 145, 148], [7680, 12, 96, 144, 258], [2352, 132, 587], [80, 1026, 2052, 4097, 1282, 2060, 2180], [1192, 5, 528, 261], [68, 130, 544, 2049, 4112, 1092, 4120], [1025, 2176, 4104, 1029, 1041, 1281, 2178], [4544, 18, 33, 1028, 2056], [264, 146, 656, 2053, 2116], [516, 1040, 644, 772, 1042, 1104], [17, 260, 640, 2112, 268, 1284, 4113]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNY : fastAccepted Color05_0000_NNNNNNYActiveInternal tree05NNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNY Color05_0000_NNNNNNYActiveInternal cover pass05NNNNNNY


def Color05_0000_NNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 68, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 516, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 28, 84, 133, 145, 146, 148, 261, 268, 532, 587, 644, 656, 772, 1029, 1041, 1042, 1044, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2116, 2177, 2178, 2180, 4113, 4120]
theorem Color05_0000_NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNY F lin cover

private def Color05_0000_NNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 17, 18, 20, 24, 33, 66, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 19, 26, 82, 131, 145, 146, 148, 259, 266, 530, 589, 642, 656, 770, 1027, 1041, 1042, 1044, 1090, 1104, 1281, 1282, 1284, 2051, 2058, 2114, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[640, 1026, 656, 1027, 1090, 1282], [20, 96, 1025, 2050, 148, 2058], [4134, 144, 1088, 2056, 145], [7680, 3, 24, 132, 259], [2352, 129, 514, 1028, 4104], [80, 768, 4097, 82, 1104, 2180], [66, 257, 528, 1281, 2114], [544, 1280, 2049, 4112, 1284, 2051, 2177, 4120], [17, 258, 2176, 266, 770, 1041, 4113], [4544, 10, 33, 2052, 26], [18, 146, 589, 1042], [130, 264, 1040, 131, 642, 1044, 2178], [1192, 260, 2112, 19, 530]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNY : fastAccepted Color05_0000_NNNNNNNYActiveInternal tree05NNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNY Color05_0000_NNNNNNNYActiveInternal cover pass05NNNNNNNY


def Color05_0000_NNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 17, 18, 20, 24, 33, 66, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 19, 26, 82, 131, 145, 146, 148, 259, 266, 530, 589, 642, 656, 770, 1027, 1041, 1042, 1044, 1090, 1104, 1281, 1282, 1284, 2051, 2058, 2114, 2177, 2178, 2180, 4113, 4120]
theorem Color05_0000_NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 20, 24, 33, 68, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 516, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 28, 76, 133, 148, 261, 265, 266, 268, 524, 595, 644, 772, 776, 1029, 1044, 1092, 1281, 1282, 1284, 2053, 2057, 2058, 2060, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 24, 2049, 2177], [144, 257, 76, 524, 1281, 2060], [9, 20, 258, 640, 1088, 2057, 4105], [7680, 12, 96, 13, 28, 268], [2352, 68, 4097], [264, 1026, 2052, 265, 2116, 2180], [130, 260, 4112, 261, 772, 1284, 2120], [5, 72, 544, 1280, 133, 1282, 2053], [768, 1028, 2176, 4104, 1029, 1092, 2178, 4120], [4544, 33, 516, 2056, 2058], [1192, 595], [129, 520, 1040, 2050, 776, 1044], [10, 132, 1025, 2112, 148, 266, 644]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNYActiveInternal tree05NNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNY Color05_0000_NNNNNNNNYActiveInternal cover pass05NNNNNNNNY


def Color05_0000_NNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 20, 24, 33, 68, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 516, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 28, 76, 133, 148, 261, 265, 266, 268, 524, 595, 644, 772, 776, 1029, 1044, 1092, 1281, 1282, 1284, 2053, 2057, 2058, 2060, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
theorem Color05_0000_NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 26, 74, 131, 146, 259, 265, 266, 268, 522, 597, 642, 770, 776, 1027, 1042, 1090, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2114, 2120, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 72, 129, 1280, 2120], [144, 768, 1025, 2050, 2058, 2114], [9, 130, 1088, 146, 265, 642, 2057, 4105], [7680, 24, 66, 257], [514, 2049, 4104, 770], [1192, 258, 597], [10, 2052, 11, 26, 74, 266, 522], [544, 1028, 131, 2051, 2177, 2178, 4120], [12, 2176, 259, 1027, 1281, 1282], [4544, 18, 33, 2056, 1042, 2060], [2352, 520, 1026, 1090], [96, 132, 264, 1040, 4097, 776, 2180], [3, 260, 640, 2112, 4112, 268, 1284]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNYActiveInternal tree05NNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNY Color05_0000_NNNNNNNNNYActiveInternal cover pass05NNNNNNNNNY


def Color05_0000_NNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 26, 74, 131, 146, 259, 265, 266, 268, 522, 597, 642, 770, 776, 1027, 1042, 1090, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2114, 2120, 2177, 2178, 2180, 4105, 4120]
theorem Color05_0000_NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 10, 12, 18, 20, 33, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 131, 133, 146, 148, 259, 261, 266, 268, 601, 642, 644, 770, 772, 1027, 1029, 1042, 1044, 1090, 1092, 1281, 1282, 1284, 2051, 2053, 2058, 2060, 2114, 2116, 2177, 2178, 2180]
private def tree05NNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 1280, 2176, 601], [1192, 18, 260, 2112, 261, 772], [2352, 3, 132, 1088, 4104, 644], [4544, 12, 33, 514, 1040, 2060], [7680, 96, 144, 257, 146, 148], [68, 640, 4112, 259, 1027, 1281, 1282, 2116], [258, 1028, 2049, 266, 770, 1044, 1092, 2177], [130, 131, 268, 642, 1284, 2178], [20, 768, 2050, 2051, 2058, 2114], [129, 544, 1026, 2056, 133, 1042, 1090], [5, 10, 1029, 2053], [66, 264, 2052, 4097, 2180], [516, 1025]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNYActiveInternal tree05NNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNY Color05_0000_NNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNY


def Color05_0000_NNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 10, 12, 18, 20, 33, 66, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 131, 133, 146, 148, 259, 261, 266, 268, 601, 642, 644, 770, 772, 1027, 1029, 1042, 1044, 1090, 1092, 1281, 1282, 1284, 2051, 2053, 2058, 2060, 2114, 2116, 2177, 2178, 2180]
theorem Color05_0000_NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 12, 17, 20, 33, 65, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 21, 69, 97, 131, 133, 145, 148, 259, 261, 265, 268, 517, 545, 602, 641, 644, 769, 772, 1027, 1029, 1041, 1044, 1089, 1092, 1281, 1282, 1284, 2051, 2053, 2057, 2060, 2113, 2116, 2177, 2178, 2180, 4105, 4113]
private def tree05NNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 513, 1040, 2056, 641, 769], [5, 2050, 21, 69, 133, 517, 1029], [129, 516, 1280, 4104, 131, 145, 2177], [7680, 20, 65, 258, 97, 148], [2352, 130, 1088, 4097, 1092, 4105], [1192, 17, 68, 768, 2116, 4113], [144, 257, 2112, 259, 261, 265, 1281], [544, 1028, 2049, 1044, 1284, 2051, 2057, 2113], [260, 1025, 2176, 268, 772, 1041, 1089, 2178], [4544, 12, 33, 545, 2060], [3, 132, 264, 644, 1027, 2180], [2052, 602, 2053], [9, 96, 640, 1026, 4112, 13, 1282]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNY Color05_0000_NNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 12, 17, 20, 33, 65, 68, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 516, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 21, 69, 97, 131, 133, 145, 148, 259, 261, 265, 268, 517, 545, 602, 641, 644, 769, 772, 1027, 1029, 1041, 1044, 1089, 1092, 1281, 1282, 1284, 2051, 2053, 2057, 2060, 2113, 2116, 2177, 2178, 2180, 4105, 4113]
theorem Color05_0000_NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 17, 18, 33, 65, 66, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 19, 67, 97, 131, 133, 145, 146, 259, 261, 265, 266, 515, 545, 604, 641, 642, 769, 770, 1027, 1029, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2113, 2114, 2177, 2178, 2180, 4105, 4113]
private def tree05NNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 129, 1088, 2056, 145, 641], [768, 1026, 2176, 4097, 1042, 1090, 4105], [5, 258, 133, 770, 1282, 2053], [3, 11, 19, 67, 131, 259, 515, 2051], [2352, 9, 66, 640, 1028], [33, 130, 604, 2178], [96, 144, 257, 146, 261, 265, 769], [18, 544, 1280, 2049, 1284, 2057, 2113, 2177], [1025, 2052, 4104, 1027, 1041, 1089, 1281, 2180], [4544, 513, 1040, 2050, 545, 2058], [264, 514, 4112, 642, 1029], [7680, 10, 65, 132, 97, 266], [1192, 17, 260, 2112, 2114, 4113]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNY Color05_0000_NNNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 17, 18, 33, 65, 66, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 19, 67, 97, 131, 133, 145, 146, 259, 261, 265, 266, 515, 545, 604, 641, 642, 769, 770, 1027, 1029, 1041, 1042, 1089, 1090, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2113, 2114, 2177, 2178, 2180, 4105, 4113]
theorem Color05_0000_NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 20, 24, 33, 65, 66, 68, 72, 80, 96, 132, 257, 258, 260, 264, 516, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 28, 69, 73, 74, 76, 84, 88, 97, 261, 265, 266, 268, 524, 580, 584, 608, 659, 772, 776, 1029, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2125, 2180, 4105, 4120]
private def tree05NNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 257, 576, 2176, 584, 1281], [9, 768, 1040, 13, 73, 2057, 4105], [68, 2056, 69, 84, 580, 1092, 2058, 2125], [7680, 5, 72, 74, 88, 261], [10, 65, 132, 97, 1089], [1192, 66, 260, 4112, 772, 2114], [1280, 2112, 659, 2116, 2120], [24, 258, 544, 2049, 1282, 2053, 2113, 4120], [96, 1028, 2050, 4104, 608, 1029, 1044, 1284], [4544, 20, 33, 520, 1026], [80, 264, 2052, 265, 266, 776, 1104, 2180], [12, 1025, 28, 76, 268, 524, 2060], [2352, 516, 1088, 4097, 1090]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNY Color05_0000_NNNNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 20, 24, 33, 65, 66, 68, 72, 80, 96, 132, 257, 258, 260, 264, 516, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 28, 69, 73, 74, 76, 84, 88, 97, 261, 265, 266, 268, 524, 580, 584, 608, 659, 772, 776, 1029, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2125, 2180, 4105, 4120]
theorem Color05_0000_NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 17, 18, 20, 24, 33, 66, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2050, 2176, 4097, 4104, 4112, 19, 26, 82, 131, 145, 146, 148, 259, 266, 515, 522, 529, 530, 532, 536, 545, 578, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1041, 1042, 1044, 1090, 1104, 1281, 1282, 1284, 2125, 2178, 4113, 4120]
private def tree05NNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[80, 132, 520, 1026, 776, 1027], [3, 264, 544, 1040, 131, 1044, 1104], [130, 1280, 592, 608, 1281, 1284, 2178], [4134, 24, 129, 576], [66, 257, 516, 4104, 644, 1090, 4120], [2352, 514, 1028, 4097, 522, 578, 642], [1192, 20, 259, 515, 769, 770], [258, 640, 656, 1282, 2125], [10, 513, 1088, 4112, 266, 545, 641], [4544, 528, 1025, 530, 532, 536], [18, 768, 2176, 19, 26, 82, 772, 1042], [7680, 33, 144, 146, 148], [17, 96, 260, 2050, 145, 529, 1041, 4113]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNY Color05_0000_NNNNNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 17, 18, 20, 24, 33, 66, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2050, 2176, 4097, 4104, 4112, 19, 26, 82, 131, 145, 146, 148, 259, 266, 515, 522, 529, 530, 532, 536, 545, 578, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1041, 1042, 1044, 1090, 1104, 1281, 1282, 1284, 2125, 2178, 4113, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 130, 257, 258, 260, 264, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 26, 67, 73, 74, 76, 82, 88, 97, 259, 265, 266, 268, 522, 578, 584, 608, 661, 770, 776, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2123, 2178, 4105, 4120]
private def tree05NNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 520, 1026, 2049], [1088, 4104, 661, 1090], [9, 514, 1280, 73, 1284, 2057, 4105], [3, 72, 76, 88, 259, 584, 1027, 2051, 2123], [4134, 768, 1040, 2112, 2113, 2120], [1192, 66, 67, 82, 578, 2114], [68, 130, 264, 4112, 265, 776, 1092, 2116], [544, 1025, 2056, 1089, 1281, 2058, 2060], [12, 18, 257, 576, 2176, 608, 1042], [7680, 96, 11, 26, 266], [33, 80, 260, 2050, 268, 1104, 2178], [24, 65, 258, 2052, 97, 770, 1282, 4120], [2352, 10, 1028, 4097, 74, 522]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNY Color05_0000_NNNNNNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 130, 257, 258, 260, 264, 514, 520, 544, 576, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 26, 67, 73, 74, 76, 82, 88, 97, 259, 265, 266, 268, 522, 578, 584, 608, 661, 770, 776, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2123, 2178, 4105, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 68, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2052, 2176, 4097, 4104, 4112, 21, 28, 84, 133, 145, 146, 148, 261, 268, 517, 524, 529, 530, 532, 536, 545, 580, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1092, 1104, 1281, 1282, 1284, 2123, 2180, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 129, 520, 1280, 536], [5, 80, 768, 133, 770, 776, 1104], [148, 532, 1044, 2123], [132, 257, 1088, 4112, 769, 2180, 4120], [2352, 68, 640, 4104, 641, 642], [4544, 12, 33, 514, 1040], [7680, 18, 260, 261, 268], [24, 130, 544, 1028, 4097, 1092, 1284], [20, 258, 513, 2176, 28, 84, 545, 1282], [1192, 528, 2052, 529, 530, 592], [516, 1026, 517, 524, 580, 644, 772, 1042], [96, 144, 1025, 146, 656, 1029, 1281], [17, 264, 576, 21, 145, 608, 1041, 4113]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNY Color05_0000_NNNNNNNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 68, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2052, 2176, 4097, 4104, 4112, 21, 28, 84, 133, 145, 146, 148, 261, 268, 517, 524, 529, 530, 532, 536, 545, 580, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1092, 1104, 1281, 1282, 1284, 2123, 2180, 4113, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 260, 516, 528, 544, 576, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 28, 69, 76, 81, 82, 84, 88, 97, 133, 145, 146, 148, 532, 580, 592, 608, 644, 656, 779, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1109, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1192, 5, 21, 69], [20, 65, 2176, 28, 97, 532, 1044, 1109, 2178], [17, 544, 2052, 81, 145, 1041, 2060, 4113], [1088, 4112, 779, 1092], [7680, 33, 72, 144], [68, 129, 1026, 76, 84, 580, 2116], [66, 132, 4104, 148, 644, 1090, 2114], [80, 82, 88, 133, 592, 1104, 2053, 2177, 2180], [24, 96, 640, 1028, 2050, 1029, 1284, 4120], [2352, 130, 516, 1025, 1089], [18, 260, 576, 2056, 4097, 146, 608, 1042], [4544, 12, 1040, 2049], [4134, 528, 1280, 2112, 656, 2113, 2120]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNY Color05_0000_NNNNNNNNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 260, 516, 528, 544, 576, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 28, 69, 76, 81, 82, 84, 88, 97, 133, 145, 146, 148, 532, 580, 592, 608, 644, 656, 779, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1109, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1026, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 26, 74, 131, 146, 259, 265, 266, 268, 515, 521, 522, 524, 530, 536, 545, 578, 584, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1109, 1282, 2051, 2057, 2058, 2060, 2114, 2120, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[520, 2050, 524, 536, 584, 2051, 2178], [18, 257, 576, 2052, 608, 2060, 2180], [24, 96, 129, 768, 770, 772, 2177, 4120], [7680, 3, 72, 131, 259], [4134, 144, 265, 521, 769, 776], [33, 640, 1026, 2056, 644, 656, 1282, 2120], [1192, 260, 513, 4112, 515], [9, 130, 516, 1280, 2112, 146, 4105], [66, 264, 268, 545, 641, 2114], [4544, 528, 2049, 530, 2057], [2352, 12, 514, 4097, 578, 642], [258, 544, 2176, 4104, 1109], [10, 132, 11, 26, 74, 266, 522, 2058]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNY Color05_0000_NNNNNNNNNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 66, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1026, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 26, 74, 131, 146, 259, 265, 266, 268, 515, 521, 522, 524, 530, 536, 545, 578, 584, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1109, 1282, 2051, 2057, 2058, 2060, 2114, 2120, 2177, 2178, 2180, 4105, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 258, 514, 528, 544, 576, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 19, 26, 67, 74, 81, 82, 84, 88, 97, 131, 145, 146, 148, 530, 578, 592, 608, 642, 656, 781, 1027, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1107, 1282, 2051, 2058, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[132, 258, 544, 1040, 2112, 2113, 2120], [1192, 17, 19, 81, 4113], [2352, 640, 1088, 4097, 642, 1092], [7680, 72, 144, 145, 146, 148], [3, 24, 96, 1028, 131, 608, 2051, 4120], [66, 2176, 67, 74, 82, 578, 1090, 1107], [2050, 4112, 781, 2114], [33, 80, 130, 84, 88, 592, 1104, 2178], [1026, 2052, 4104, 1027, 1042, 1282, 2116, 2180], [4544, 20, 514, 2049, 1044], [4134, 576, 1025, 2056, 1041], [18, 68, 129, 1280, 26, 530, 2177], [10, 65, 528, 97, 656, 1089, 2058]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNY Color05_0000_NNNNNNNNNNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 258, 514, 528, 544, 576, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 19, 26, 67, 74, 81, 82, 84, 88, 97, 131, 145, 146, 148, 530, 578, 592, 608, 642, 656, 781, 1027, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1107, 1282, 2051, 2058, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 20, 24, 33, 68, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1028, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 28, 76, 133, 148, 261, 265, 266, 268, 517, 521, 522, 524, 532, 536, 545, 580, 584, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1107, 1284, 2053, 2057, 2058, 2060, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2352, 4097, 76, 524, 580, 584], [9, 68, 2176, 265, 521, 2178, 4105], [24, 513, 2052, 545, 641, 769, 2116, 4120], [7680, 258, 133, 148, 266], [132, 264, 776, 1107, 2180], [33, 72, 640, 1028, 642, 656, 1284, 2120], [10, 96, 516, 4112, 517, 644, 772, 2058], [129, 528, 1280, 2050, 4104, 532], [12, 130, 544, 13, 28, 268, 608, 2060], [4544, 5, 520, 522, 536, 2053], [1192, 260, 514, 2112, 261], [20, 768, 2049, 770, 2057, 2177], [4134, 144, 257, 576, 2056]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNY : fastAccepted Color05_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal tree05NNNNNNNNNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNY Color05_0000_NNNNNNNNNNNNNNNNNNNNYActiveInternal cover pass05NNNNNNNNNNNNNNNNNNNNY


def Color05_0000_NNNNNNNNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 20, 24, 33, 68, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1028, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 28, 76, 133, 148, 261, 265, 266, 268, 517, 521, 522, 524, 532, 536, 545, 580, 584, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1107, 1284, 2053, 2057, 2058, 2060, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 21, 28, 69, 76, 81, 82, 84, 88, 97, 133, 145, 146, 148, 261, 268, 517, 524, 529, 530, 532, 536, 545, 577, 578, 580, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNYY : List Nat := [4134, 1192, 2352, 4544, 7680, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 21, 76, 82, 88, 97, 146, 268, 524, 530, 536, 545, 577, 578, 580, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNYY : EFLTwoFivesTwoQuads.Tree := .leaf [[4544, 520, 1025, 2050, 524, 536], [7680, 80, 132, 257, 82, 88], [1192, 768, 2112, 21, 2114], [2352, 516, 11, 580, 644], [4134, 72, 144, 1280, 656, 1281, 2120], [576, 1028, 2176, 577, 578, 584, 592, 608, 1284], [129, 1088, 770, 776, 1092, 1104, 2177], [12, 65, 514, 97, 268, 530, 642, 1089, 2113], [68, 130, 513, 1040, 76, 545, 769, 2178], [24, 33, 66, 260, 772, 1090, 4120], [96, 258, 640, 2056, 4112, 641, 1282, 2060], [264, 528, 1026, 2052, 4097, 2116, 2180], [18, 544, 2049, 4104, 146, 1042]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNYY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNYY tree05NNNNNNNNNNNNNNNNNNNNNYY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNYY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNYY act05NNNNNNNNNNNNNNNNNNNNNYY cover pass05NNNNNNNNNNNNNNNNNNNNNYY

private def act05NNNNNNNNNNNNNNNNNNNNNYN : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 69, 76, 81, 82, 84, 88, 97, 133, 145, 146, 148, 261, 268, 517, 524, 529, 530, 532, 536, 545, 577, 578, 580, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNYNY : List Nat := [4134, 1192, 2352, 4544, 7680, 12, 17, 18, 20, 24, 33, 66, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 69, 82, 88, 145, 146, 148, 268, 524, 529, 530, 532, 536, 545, 578, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1041, 1042, 1044, 1090, 1104, 1281, 1282, 1284, 2060, 2114, 2120, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNYNY : EFLTwoFivesTwoQuads.Tree := .leaf [[17, 2112, 268, 772, 776, 1041], [264, 544, 1040, 2176, 69, 1042], [20, 257, 576, 2050, 584, 608, 1044, 2178], [7680, 12, 96, 144, 258, 145], [2352, 640, 1088, 4104, 641, 642, 644], [4134, 80, 129, 768, 88, 1104, 2177], [1192, 514, 2052, 4112, 578, 770, 4113], [260, 528, 11, 592, 656, 1284], [18, 1025, 2056, 82, 146, 530, 1281, 2060], [72, 130, 513, 1028, 529, 545, 769, 2120], [4544, 516, 1026, 2049, 524, 532], [24, 33, 66, 28, 536, 1090, 2114, 4120], [132, 520, 1280, 4097, 148, 1282, 2180]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNYNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNYNY tree05NNNNNNNNNNNNNNNNNNNNNYNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNYNY act05NNNNNNNNNNNNNNNNNNNNNYNY cover pass05NNNNNNNNNNNNNNNNNNNNNYNY

private def act05NNNNNNNNNNNNNNNNNNNNNYNN : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 76, 81, 82, 84, 88, 97, 133, 145, 146, 148, 261, 268, 517, 524, 529, 530, 532, 536, 545, 577, 578, 580, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNYNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 76, 97, 133, 145, 146, 148, 261, 268, 517, 524, 545, 592, 641, 642, 644, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNYNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 513, 1040, 2056, 641, 769], [12, 130, 257, 592, 1281, 2178], [33, 1280, 4112, 76, 545, 1282, 2060, 2116, 2120], [7680, 65, 144, 264, 97, 146, 148], [2352, 132, 1088, 11, 644], [1192, 516, 2050, 4097, 2114, 4113], [4544, 20, 514, 2049, 28, 1044], [768, 1025, 2052, 4104, 770, 1041, 1089, 2180], [68, 129, 258, 520, 145, 1092, 2177], [72, 260, 544, 1026, 1042], [5, 18, 96, 133, 261, 517, 1029, 2053], [17, 66, 2176, 268, 524, 772, 776, 1090], [24, 640, 1028, 2112, 642, 1284, 2113, 4120]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNYNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNYNNY tree05NNNNNNNNNNNNNNNNNNNNNYNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNYNNY act05NNNNNNNNNNNNNNNNNNNNNYNNY cover pass05NNNNNNNNNNNNNNNNNNNNNYNNY

private def act05NNNNNNNNNNNNNNNNNNNNNYNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 76, 81, 82, 84, 88, 97, 133, 145, 146, 148, 261, 268, 517, 524, 529, 530, 532, 536, 545, 577, 578, 580, 584, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNYNNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 76, 81, 82, 84, 88, 97, 145, 146, 148, 268, 517, 530, 536, 578, 584, 608, 642, 656, 770, 776, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNYNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2352, 68, 640, 11, 1092], [4544, 528, 1025, 2052, 530, 536], [1192, 80, 82, 517], [7680, 20, 33, 258, 28, 84, 148], [4134, 129, 768, 1088, 2056, 1104], [264, 576, 1040, 2176, 4097, 608, 1042, 1044], [144, 1026, 76, 145, 656, 1282, 2060, 2116, 2120], [24, 66, 132, 257, 578, 1090, 2180, 4120], [12, 65, 130, 81, 97, 268, 642, 1089, 2113], [72, 514, 1028, 2049, 88, 770, 2177], [17, 260, 544, 2112, 4104, 1041, 2114], [18, 96, 520, 1280, 146, 1281, 1284], [2050, 4112, 584, 776, 2178, 4113]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNYNNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNYNNNY tree05NNNNNNNNNNNNNNNNNNNNNYNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNYNNNY act05NNNNNNNNNNNNNNNNNNNNNYNNNY cover pass05NNNNNNNNNNNNNNNNNNNNNYNNNY

private def act05NNNNNNNNNNNNNNNNNNNNNYNNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 76, 81, 82, 84, 88, 97, 133, 145, 146, 148, 261, 268, 524, 529, 530, 532, 536, 545, 577, 578, 580, 584, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNYNNNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 18, 20, 24, 33, 66, 68, 72, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 76, 81, 133, 146, 148, 261, 268, 524, 530, 532, 536, 545, 578, 580, 584, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1042, 1044, 1090, 1092, 1281, 1282, 1284, 2053, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNYNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1192, 516, 2112, 4097, 532, 772, 2114], [4134, 768, 2176, 81, 776], [4544, 528, 1025, 2052, 530, 2060], [2352, 11, 580, 644], [12, 257, 2050, 4112, 76, 524, 1281], [68, 513, 1026, 4104, 545, 641, 769, 1042, 2116], [96, 260, 640, 1040, 2056, 261, 642], [5, 18, 576, 1280, 146, 584, 608, 2053], [33, 72, 144, 258, 148, 656, 1282, 2120], [7680, 66, 129, 264, 268], [20, 514, 2049, 28, 578, 770, 1044, 2177], [24, 132, 544, 1088, 133, 1090, 2180, 4120], [130, 520, 1028, 536, 1029, 1092, 1284, 2178]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNYNNNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNYNNNNY tree05NNNNNNNNNNNNNNNNNNNNNYNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNYNNNNY act05NNNNNNNNNNNNNNNNNNNNNYNNNNY cover pass05NNNNNNNNNNNNNNNNNNNNNYNNNNY

private def act05NNNNNNNNNNNNNNNNNNNNNYNNNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 76, 82, 84, 88, 97, 133, 145, 146, 148, 261, 268, 524, 529, 530, 532, 536, 545, 577, 578, 580, 584, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNYNNNNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 76, 82, 88, 97, 133, 145, 146, 261, 268, 532, 545, 577, 578, 584, 608, 641, 642, 769, 770, 776, 1029, 1041, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNYNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1192, 768, 2112, 2113, 2114, 2116], [144, 576, 1280, 2052, 145, 146, 584, 608], [4544, 11, 532], [65, 260, 2050, 4112, 97, 268, 577, 1089, 2178], [2352, 129, 520, 1088, 133], [17, 68, 258, 2176, 76, 1092, 4113], [7680, 5, 18, 96, 261], [12, 66, 513, 1040, 545, 641, 769, 2060], [514, 1025, 4104, 578, 642, 770, 1029, 1041], [24, 544, 1026, 2049, 88, 1282, 2053, 2177, 4120], [33, 132, 264, 82, 776, 1042, 1090, 1104, 2180], [4134, 72, 257, 640, 1281, 2120], [80, 130, 1028, 2056, 4097, 1284]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNYNNNNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNYNNNNNY tree05NNNNNNNNNNNNNNNNNNNNNYNNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNYNNNNNY act05NNNNNNNNNNNNNNNNNNNNNYNNNNNY cover pass05NNNNNNNNNNNNNNNNNNNNNYNNNNNY

private def act05NNNNNNNNNNNNNNNNNNNNNYNNNNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 28, 76, 82, 84, 88, 97, 133, 145, 146, 148, 261, 268, 524, 529, 530, 536, 545, 577, 578, 580, 584, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNYNNNNNN : EFLTwoFivesTwoQuads.Tree := .split 76 (.leaf [[66, 144, 257, 261, 578, 1281], [4134, 513, 1040, 2056, 577, 769], [24, 65, 516, 1026, 97, 644, 1282, 2113, 4120], [1192, 514, 2049, 4112, 770, 2053], [2352, 640, 642, 1029, 1089], [18, 33, 260, 2112, 146, 545, 1042], [132, 576, 1280, 11, 148, 608, 2180], [129, 768, 1088, 772, 1090, 1104, 2177], [7680, 5, 80, 264, 82, 133], [4544, 528, 1025, 2052, 530, 536], [1028, 2050, 4104, 145, 529, 641, 656, 1284, 2114], [17, 258, 544, 2176, 76, 1041, 4113], [20, 96, 130, 520, 4097, 776, 1044, 2178]]) (.split 577 (.leaf [[4134, 80, 520, 1025, 2176, 776], [4544, 20, 544, 11, 1044], [5, 640, 4104, 82, 1042, 1090, 1104, 2053], [7680, 66, 144, 264, 145, 148], [2352, 130, 516, 1088, 4097, 524], [1280, 2052, 4112, 577, 2060, 2180], [1192, 68, 257, 514, 84, 2116], [12, 17, 768, 2112, 770, 1041, 4113], [528, 2050, 261, 536, 1029, 1281, 2114, 2178], [33, 1028, 2056, 530, 642, 656, 1092], [72, 132, 258, 1040, 133, 644, 2120], [24, 129, 1026, 28, 88, 1282, 2177, 4120], [18, 96, 260, 2049, 146, 268, 772, 1284]]) (.split 28 (.leaf [[68, 513, 4104, 529, 545, 641, 769, 1092, 2116], [129, 258, 576, 145, 580, 584, 608, 1282, 2177], [132, 257, 4112, 578, 1090, 2114], [1192, 80, 514, 2052, 2053], [2352, 72, 1028, 4097, 642], [768, 1040, 2176, 770, 776, 1041, 1104, 2180], [7680, 96, 144, 260, 11], [4134, 65, 264, 528, 656, 1089, 2113], [17, 516, 1088, 2050, 644, 772, 4113], [4544, 544, 1026, 2049, 28], [33, 130, 520, 1280, 97, 146, 1284, 2178], [66, 640, 1025, 2056, 82, 1029, 1281], [5, 18, 2112, 133, 261, 530, 1042, 2120]]) (.split 82 (.leaf [[7680, 96, 132, 11, 148], [4544, 5, 520, 536, 1029, 2053], [1192, 82, 261, 769, 772], [2352, 516, 1025, 524, 644, 1089], [4134, 528, 1280, 2112, 656, 2113, 2120], [129, 576, 1026, 133, 145, 584, 608, 1282, 2177], [68, 258, 513, 4104, 529, 545, 641, 1092, 2116], [17, 768, 2052, 770, 1041, 2060, 2180, 4113], [20, 65, 264, 2176, 97, 776, 1044, 2178], [144, 257, 2056, 580, 1281], [72, 130, 260, 544, 1040, 4097], [12, 514, 1088, 2049, 4112, 268, 642], [24, 33, 640, 1028, 2050, 1284, 4120]]) (.split 133 (.leaf [[4134, 72, 144, 257, 769, 1281, 2120], [24, 33, 576, 1280, 2176, 580, 2178, 4120], [2352, 640, 1088, 1089, 1092], [7680, 20, 65, 130, 264], [4544, 1040, 11, 1044], [17, 66, 516, 772, 1041, 2114, 4113], [96, 258, 1028, 2056, 4112, 97, 608], [260, 528, 2112, 536, 656, 1284, 2113], [80, 544, 2050, 88, 133, 1104], [513, 1026, 2052, 4104, 529, 545, 1090, 1282], [12, 514, 1025, 268, 530, 578, 642, 2060], [1192, 68, 768, 4097, 84, 770, 2116], [18, 520, 2049, 146, 524, 584, 776, 1042]]) (.split 529 (.leaf [[4544, 12, 1026, 529, 2060], [7680, 20, 11, 84, 148], [4134, 80, 129, 264, 776, 1104, 2177], [1192, 68, 768, 4112, 770, 2116], [2352, 520, 1088, 1089, 1090, 1092], [144, 576, 1280, 2049, 578, 580, 584, 608], [33, 72, 258, 516, 88, 644, 1282, 2120], [1040, 2050, 4097, 268, 524, 772, 2114, 2178], [5, 96, 130, 4104, 146, 261, 642, 1029, 2053], [24, 66, 257, 544, 2052, 1281, 2180, 4120], [65, 514, 1028, 2176, 97, 1044, 1284], [18, 260, 640, 2112, 1042, 2113], [132, 1025, 2056]]) (.split 580 (.leaf [[4134, 80, 1025, 2176, 88, 1281], [5, 130, 544, 1040, 4104, 261, 1104, 2178], [144, 260, 2112, 11, 656, 1284], [7680, 18, 33, 264, 146, 268], [2352, 12, 640, 1088, 642, 1089], [66, 768, 2052, 4097, 1090, 2060, 2180], [1192, 257, 4112, 769, 2114], [65, 132, 520, 1026, 97, 776, 1042, 2113], [17, 1280, 2056, 145, 580, 1282, 4113], [20, 513, 2050, 148, 545, 1044], [72, 514, 770, 1029, 1041, 2120], [24, 96, 129, 258, 1028, 641, 2177, 4120], [4544, 528, 2049, 530, 536, 2053]]) (.leaf [[17, 768, 2112, 145, 772, 776, 1041, 2114, 4113], [65, 260, 640, 97, 268, 642, 656, 1089, 2113], [257, 576, 1040, 2176, 4104, 261, 578, 608], [7680, 20, 11, 84, 148], [2352, 516, 1088, 4097, 524, 644, 1090], [24, 66, 132, 1025, 536, 1281, 2180, 4120], [12, 80, 513, 2050, 545, 641, 769, 1104], [130, 520, 1028, 1029, 1044, 1092, 1284, 2178], [4134, 72, 129, 1280, 88, 584, 2177], [18, 96, 264, 2049, 146, 530, 1042, 2053], [4544, 33, 528, 1026, 2052, 2060], [5, 144, 258, 544, 2056, 1282, 2120], [1192, 68, 514, 4112, 770, 2116]])))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNYNNNNNN : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNYNNNNNN tree05NNNNNNNNNNNNNNNNNNNNNYNNNNNN = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNNNNNN) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNYNNNNNN act05NNNNNNNNNNNNNNNNNNNNNYNNNNNN cover pass05NNNNNNNNNNNNNNNNNNNNNYNNNNNN

private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 532 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYNNNNN.filter (keepWith 13 532) = act05NNNNNNNNNNNNNNNNNNNNNYNNNNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNNNNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYNNNNN.filter (fun y => y != 532) = act05NNNNNNNNNNNNNNNNNNNNNYNNNNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNNNNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 81 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYNNNN.filter (keepWith 13 81) = act05NNNNNNNNNNNNNNNNNNNNNYNNNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNNNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYNNNN.filter (fun y => y != 81) = act05NNNNNNNNNNNNNNNNNNNNNYNNNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNNNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNNN) : Colourable 13 13 F := by
  apply colorSplit lin 517 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYNNN.filter (keepWith 13 517) = act05NNNNNNNNNNNNNNNNNNNNNYNNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYNNN.filter (fun y => y != 517) = act05NNNNNNNNNNNNNNNNNNNNNYNNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNYNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYNN) : Colourable 13 13 F := by
  apply colorSplit lin 592 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYNN.filter (keepWith 13 592) = act05NNNNNNNNNNNNNNNNNNNNNYNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYNN.filter (fun y => y != 592) = act05NNNNNNNNNNNNNNNNNNNNNYNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNYN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNYN) : Colourable 13 13 F := by
  apply colorSplit lin 69 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYN.filter (keepWith 13 69) = act05NNNNNNNNNNNNNNNNNNNNNYNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNYN.filter (fun y => y != 69) = act05NNNNNNNNNNNNNNNNNNNNNYNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F := by
  apply colorSplit lin 21 cover
  · have h : Color05_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal.filter (keepWith 13 21) = act05NNNNNNNNNNNNNNNNNNNNNYY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYY F lin
  · have h : Color05_0000_NNNNNNNNNNNNNNNNNNNNNYActiveInternal.filter (fun y => y != 21) = act05NNNNNNNNNNNNNNNNNNNNNYN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNYN F lin


def Color05_0000_NNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 12, 17, 18, 20, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 11, 21, 28, 69, 76, 81, 82, 84, 88, 97, 133, 145, 146, 148, 261, 268, 517, 524, 529, 530, 532, 536, 545, 577, 578, 580, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1029, 1041, 1042, 1044, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 67, 73, 74, 76, 82, 88, 97, 131, 146, 259, 265, 266, 268, 515, 521, 522, 524, 530, 536, 545, 577, 578, 580, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNYY : List Nat := [4134, 1192, 2352, 4544, 7680, 9, 10, 12, 18, 24, 33, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 67, 76, 88, 146, 265, 266, 268, 521, 522, 524, 530, 536, 545, 580, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1042, 1092, 1104, 1281, 1282, 1284, 2057, 2058, 2060, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNNYY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 640, 1280, 2056, 656, 2057, 2120], [24, 544, 1088, 2176, 26, 2177, 2180, 4120], [1192, 768, 4112, 67, 772], [7680, 96, 264, 21], [2352, 516, 1026, 4104, 644, 4105], [80, 129, 2052, 266, 522, 770, 776, 1104], [144, 258, 2049, 76, 524, 580, 584, 1282], [10, 132, 257, 528, 592, 1281, 2058], [72, 130, 260, 4097, 88, 642, 1284, 2178], [4544, 33, 520, 1028, 2050, 536], [9, 68, 514, 265, 530, 1092], [513, 1040, 2112, 521, 545, 641, 769, 1042, 2116], [12, 18, 576, 1025, 146, 268, 608, 2060]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNYY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNYY tree05NNNNNNNNNNNNNNNNNNNNNNYY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNYY act05NNNNNNNNNNNNNNNNNNNNNNYY cover pass05NNNNNNNNNNNNNNNNNNNNNNYY

private def act05NNNNNNNNNNNNNNNNNNNNNNYN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 73, 74, 76, 82, 88, 97, 131, 146, 259, 265, 266, 268, 515, 521, 522, 524, 530, 536, 545, 577, 578, 580, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNYNY : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 82, 97, 131, 146, 259, 265, 266, 268, 515, 530, 545, 584, 641, 642, 644, 656, 769, 770, 772, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNNYNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 80, 129, 264, 641, 2177], [2352, 1025, 584, 1027], [544, 1280, 2050, 21, 2058, 2114, 2178], [3, 96, 260, 4112, 131, 268, 1284, 2051], [24, 68, 130, 257, 1281, 2116, 4120], [1040, 2052, 259, 515, 769, 770, 1104, 2060, 2180], [18, 65, 516, 26, 97, 146, 1089, 2113], [132, 513, 1026, 4104, 545, 1042, 1090, 1282], [9, 640, 2112, 265, 642, 644, 656, 4105], [4544, 514, 1028, 2056, 530, 2057], [7680, 12, 33, 144, 258], [1192, 66, 768, 2049, 82, 772], [10, 528, 1088, 2176, 4097, 266, 1092]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNYNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNYNY tree05NNNNNNNNNNNNNNNNNNNNNNYNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNYNY act05NNNNNNNNNNNNNNNNNNNNNNYNY cover pass05NNNNNNNNNNNNNNNNNNNNNNYNY

private def act05NNNNNNNNNNNNNNNNNNNNNNYNN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 73, 74, 76, 82, 88, 97, 131, 146, 259, 265, 266, 268, 515, 521, 522, 524, 530, 536, 545, 577, 578, 580, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNYNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 73, 74, 76, 82, 88, 97, 146, 265, 266, 268, 515, 524, 536, 580, 592, 608, 644, 656, 772, 776, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNNYNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[1192, 66, 768, 21, 2114], [4544, 520, 1026, 2049, 524, 536], [2352, 72, 76, 515], [7680, 10, 33, 132, 26, 74, 266], [4134, 257, 640, 1040, 2112, 2120], [144, 576, 1280, 2056, 4097, 608, 2058, 2060], [264, 2052, 82, 265, 776, 1042, 1090, 1104, 2180], [24, 68, 129, 258, 580, 1282, 2116, 4120], [18, 65, 260, 73, 97, 146, 772, 1089, 2113], [80, 516, 1025, 2050, 88, 644, 1281], [9, 130, 544, 1088, 4112, 1092, 2057], [12, 96, 528, 2176, 268, 2177, 2178], [1028, 4104, 592, 656, 1284, 4105]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNYNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNYNNY tree05NNNNNNNNNNNNNNNNNNNNNNYNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNYNNY act05NNNNNNNNNNNNNNNNNNNNNNYNNY cover pass05NNNNNNNNNNNNNNNNNNNNNNYNNY

private def act05NNNNNNNNNNNNNNNNNNNNNNYNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 73, 74, 76, 82, 88, 97, 131, 146, 259, 265, 266, 268, 521, 522, 524, 530, 536, 545, 577, 578, 580, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNYNNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 12, 18, 24, 33, 66, 68, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 73, 82, 131, 146, 259, 266, 268, 522, 524, 530, 536, 545, 578, 580, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2058, 2060, 2114, 2116, 2177, 2178, 2180, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNNYNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[7680, 144, 260, 73], [12, 513, 1026, 545, 641, 1042, 1090, 1282, 2060], [66, 264, 640, 1025, 644, 656, 2114], [24, 576, 1028, 2049, 578, 1284, 2177, 4120], [10, 33, 516, 1040, 2176, 266, 580], [130, 1088, 131, 146, 268, 524, 772, 776, 2178], [1192, 258, 2112, 4112, 259, 770, 2116], [4544, 3, 520, 536, 1027, 2051], [544, 1280, 2050, 21, 608, 2058], [18, 96, 132, 257, 26, 530, 1281, 2180], [4134, 129, 528, 2056, 592], [2352, 68, 514, 4097, 522, 642, 1092], [80, 768, 2052, 4104, 82, 769, 1104]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNYNNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNYNNNY tree05NNNNNNNNNNNNNNNNNNNNNNYNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNYNNNY act05NNNNNNNNNNNNNNNNNNNNNNYNNNY cover pass05NNNNNNNNNNNNNNNNNNNNNNYNNNY

private def act05NNNNNNNNNNNNNNNNNNNNNNYNNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 74, 76, 82, 88, 97, 131, 146, 259, 265, 266, 268, 521, 522, 524, 530, 536, 545, 577, 578, 580, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNYNNNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 516, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 76, 82, 88, 97, 131, 146, 259, 265, 268, 522, 545, 577, 580, 592, 608, 641, 644, 656, 769, 772, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNNYNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[33, 72, 258, 640, 76, 88, 1282, 2120], [7680, 9, 68, 130], [1025, 2112, 4112, 522, 1281, 2116], [96, 144, 260, 2050, 97, 268, 772], [24, 1028, 131, 1092, 1284, 2051, 2177, 2178, 4120], [2352, 516, 1026, 4097, 580, 644, 4105], [1192, 66, 768, 21, 2114], [132, 257, 1088, 265, 769, 1090, 2180], [4134, 65, 264, 528, 656, 1089, 2113], [4544, 544, 1040, 2049, 1042, 2057], [18, 513, 1280, 2056, 146, 545, 577, 2060], [80, 129, 2052, 4104, 82, 641, 1104], [3, 12, 576, 2176, 259, 592, 608, 1027]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNYNNNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNYNNNNY tree05NNNNNNNNNNNNNNNNNNNNNNYNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNYNNNNY act05NNNNNNNNNNNNNNNNNNNNNNYNNNNY cover pass05NNNNNNNNNNNNNNNNNNNNNNYNNNNY

private def act05NNNNNNNNNNNNNNNNNNNNNNYNNNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 74, 76, 82, 88, 97, 131, 146, 259, 265, 266, 268, 521, 524, 530, 536, 545, 577, 578, 580, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNNYNNNNN : EFLTwoFivesTwoQuads.Tree := .split 82 (.leaf [[4134, 72, 129, 768, 1040, 2120], [132, 258, 576, 266, 577, 608, 1282, 2180], [12, 544, 2049, 76, 268, 2051, 2177], [7680, 10, 33, 68, 144], [24, 257, 1088, 2176, 259, 536, 1092, 4120], [9, 260, 82, 772, 1284, 2057, 4105], [2352, 3, 516, 131, 524, 580, 1027], [65, 640, 1280, 4104, 97, 642, 644, 2113], [1192, 514, 2112, 4097, 770], [4544, 520, 2050, 21], [264, 513, 1026, 2052, 545, 641, 2116], [96, 130, 1028, 4112, 265, 521, 769, 776, 2178], [528, 1025, 2056, 656, 1089, 1281, 2058, 2060]]) (.split 577 (.leaf [[4134, 80, 520, 1280, 2049, 2177], [9, 18, 544, 1028, 146, 1092, 1284, 2057, 4105], [1192, 514, 2112, 21, 770], [7680, 3, 144, 264, 268], [2050, 4112, 524, 772, 776, 2051, 2114, 2178], [24, 68, 258, 259, 536, 1282, 2116, 4120], [33, 72, 130, 260, 88, 642, 2120], [96, 257, 1040, 2176, 265, 1042, 2180], [2352, 66, 640, 4097, 74, 644, 1090], [4544, 516, 1026, 2056, 1027], [12, 528, 1025, 76, 530, 656, 1281, 2060], [129, 768, 1088, 2052, 4104, 131, 1104], [10, 132, 26, 266, 577, 2058]]) (.split 26 (.leaf [[4134, 1040, 2112, 265, 521, 776], [9, 144, 576, 1280, 2050, 580, 608, 4105], [129, 260, 520, 1026, 1090, 2177], [258, 513, 76, 545, 641, 1282, 2060, 2116, 2120], [2352, 72, 640, 1025, 642, 644], [33, 514, 1088, 2052, 4104, 770, 1104, 2180], [96, 132, 257, 2056, 4112, 259, 769, 1281], [528, 1028, 2049, 592, 656, 1284, 2051, 2057], [65, 768, 26, 97, 772, 1089, 2113], [4544, 3, 516, 524, 1027], [68, 264, 544, 2176, 4097, 1092, 2178], [1192, 66, 21, 578, 2114], [7680, 12, 80, 130, 131, 268]]) (.split 76 (.leaf [[7680, 96, 258, 21, 266], [4544, 3, 528, 536, 1027, 2051], [1192, 514, 2049, 530, 770, 2113], [2352, 76, 131, 641, 642], [4134, 520, 1088, 2176, 776, 1089, 1104], [257, 576, 2052, 259, 265, 592, 608, 1281, 2180], [66, 132, 513, 4112, 521, 545, 769, 1090, 2114], [9, 640, 1026, 644, 1042, 1282, 2057, 4105], [10, 65, 144, 1280, 97, 656, 1284, 2058], [129, 264, 1040, 578, 2177], [80, 130, 260, 544, 2056, 4097], [18, 516, 1025, 2112, 4104, 146, 772], [24, 33, 768, 1028, 2050, 2178, 4120]]) (.split 259 (.leaf [[12, 33, 1088, 2176, 268, 524, 1104, 2178], [10, 129, 576, 4112, 608, 1284, 2058], [4134, 528, 1025, 536, 592], [7680, 80, 132, 259], [66, 4104, 21, 578, 1090, 2114], [96, 520, 1040, 2052, 521, 776, 1042, 2180], [1192, 18, 513, 2112, 2116], [2352, 516, 1026, 4097, 580, 644, 4105], [144, 544, 1280, 2056, 146, 545, 2060, 2120], [24, 65, 130, 260, 97, 642, 1089, 2113, 4120], [68, 264, 640, 2050, 641, 656, 1092], [72, 768, 2049, 74, 88, 772, 2177], [4544, 9, 514, 1028, 530, 2057]]) (.split 521 (.leaf [[4544, 18, 2052, 521, 1042], [7680, 10, 21, 74, 266], [4134, 72, 144, 257, 656, 1281, 2120], [1192, 528, 2112, 2113, 2114, 2116], [2352, 66, 640, 4104, 644, 1090], [264, 576, 1025, 2176, 578, 580, 592, 608], [33, 80, 132, 514, 88, 770, 1104, 2180], [1028, 2056, 4097, 146, 530, 642, 1092, 1284], [3, 96, 260, 4112, 131, 268, 772, 1027, 2051], [24, 68, 129, 544, 1026, 1282, 2177, 4120], [65, 516, 1280, 2050, 97, 2058, 2178], [12, 130, 768, 1088, 1089, 2060], [258, 1040, 2049]]) (.split 578 (.leaf [[4134, 72, 1025, 2176, 1281], [65, 516, 2050, 97, 524, 644, 772, 1089], [130, 513, 1280, 2056, 4112, 545, 1284, 2120], [7680, 96, 144, 264, 146, 265, 268], [2352, 132, 4097, 578], [9, 260, 544, 1040, 1042, 1104, 2057, 4105], [1192, 18, 257, 2112, 769, 2116], [68, 520, 131, 536, 776, 1092, 2051, 2178], [640, 1088, 21, 266, 2058], [4544, 12, 33, 528, 1026, 2060], [80, 129, 258, 4104, 641, 1282, 2177], [3, 24, 768, 2052, 88, 1027, 2180, 4120], [10, 1028, 2049, 656, 2113]]) (.leaf [[4544, 12, 1025, 524, 1027, 2060], [96, 129, 514, 1028, 2056, 530, 770], [9, 68, 528, 1026, 265, 656, 2057, 4105], [10, 144, 544, 1280, 4097, 74, 1284, 2058], [33, 66, 520, 2052, 536, 776, 1090, 2180], [4134, 80, 264, 2176, 592, 1104, 2177], [1192, 768, 2050, 21, 2114], [3, 72, 516, 88, 131, 772, 2051], [132, 258, 2049, 4112, 266, 644, 1282, 2113], [513, 1040, 2112, 545, 641, 769, 1042, 2116, 2120], [7680, 18, 65, 260, 97, 146, 268], [24, 130, 257, 576, 580, 608, 1281, 2178, 4120], [2352, 640, 1088, 4104, 642, 1089, 1092]])))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNYNNNNN : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNYNNNNN tree05NNNNNNNNNNNNNNNNNNNNNNYNNNNN = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYNNNNN) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNYNNNNN act05NNNNNNNNNNNNNNNNNNNNNNYNNNNN cover pass05NNNNNNNNNNNNNNNNNNNNNNYNNNNN

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 522 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNYNNNN.filter (keepWith 13 522) = act05NNNNNNNNNNNNNNNNNNNNNNYNNNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYNNNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNYNNNN.filter (fun y => y != 522) = act05NNNNNNNNNNNNNNNNNNNNNNYNNNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYNNNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYNNN) : Colourable 13 13 F := by
  apply colorSplit lin 73 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNYNNN.filter (keepWith 13 73) = act05NNNNNNNNNNNNNNNNNNNNNNYNNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYNNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNYNNN.filter (fun y => y != 73) = act05NNNNNNNNNNNNNNNNNNNNNNYNNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYNNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYNN) : Colourable 13 13 F := by
  apply colorSplit lin 515 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNYNN.filter (keepWith 13 515) = act05NNNNNNNNNNNNNNNNNNNNNNYNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNYNN.filter (fun y => y != 515) = act05NNNNNNNNNNNNNNNNNNNNNNYNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNYN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNYN) : Colourable 13 13 F := by
  apply colorSplit lin 584 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNYN.filter (keepWith 13 584) = act05NNNNNNNNNNNNNNNNNNNNNNYNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNYN.filter (fun y => y != 584) = act05NNNNNNNNNNNNNNNNNNNNNNYNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F := by
  apply colorSplit lin 67 cover
  · have h : Color05_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal.filter (keepWith 13 67) = act05NNNNNNNNNNNNNNNNNNNNNNYY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYY F lin
  · have h : Color05_0000_NNNNNNNNNNNNNNNNNNNNNNYActiveInternal.filter (fun y => y != 67) = act05NNNNNNNNNNNNNNNNNNNNNNYN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNYN F lin


def Color05_0000_NNNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 9, 10, 12, 18, 24, 33, 65, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 21, 26, 67, 73, 74, 76, 82, 88, 97, 131, 146, 259, 265, 266, 268, 515, 521, 522, 524, 530, 536, 545, 577, 578, 580, 584, 592, 608, 641, 642, 644, 656, 769, 770, 772, 776, 1027, 1042, 1089, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2057, 2058, 2060, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNNNNNNNNNY F lin cover

private def Color05_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 18, 20, 24, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 19, 25, 26, 28, 74, 76, 82, 84, 88, 131, 133, 145, 146, 148, 259, 261, 265, 266, 268, 522, 524, 530, 532, 536, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1041, 1042, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNNYY : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 12, 17, 20, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 26, 76, 84, 131, 133, 145, 148, 259, 261, 265, 268, 524, 532, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1041, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4113]
private def tree05NNNNNNNNNNNNNNNNNNNNNNNYY : EFLTwoFivesTwoQuads.Tree := .leaf [[144, 1025, 2112, 4104, 656, 1027, 1029, 1281], [4134, 9, 768, 1088, 2176, 1104], [544, 1040, 2050, 13, 261, 265, 268, 2114, 2178], [7680, 5, 96, 26, 133], [2352, 66, 640, 4097, 644, 1090, 4105], [80, 264, 1026, 2052, 776, 2053, 2180], [1192, 68, 257, 84, 259, 2116], [514, 1028, 2049, 4112, 642, 770, 1092, 2057], [129, 260, 528, 131, 1284, 2177], [4544, 3, 20, 520, 1044, 2051], [12, 17, 258, 76, 145, 524, 1041, 2060, 4113], [33, 72, 130, 516, 532, 772, 2120], [132, 1280, 2056, 148, 577, 1282]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNNYY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNNYY tree05NNNNNNNNNNNNNNNNNNNNNNNYY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNNYY act05NNNNNNNNNNNNNNNNNNNNNNNYY cover pass05NNNNNNNNNNNNNNNNNNNNNNNYY

private def act05NNNNNNNNNNNNNNNNNNNNNNNYN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 18, 20, 24, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 19, 25, 28, 74, 76, 82, 84, 88, 131, 133, 145, 146, 148, 259, 261, 265, 266, 268, 522, 524, 530, 532, 536, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1041, 1042, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNNYNY : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 10, 17, 18, 20, 24, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 19, 74, 82, 84, 88, 131, 145, 146, 148, 259, 266, 522, 530, 532, 536, 577, 642, 644, 656, 770, 772, 776, 1027, 1041, 1042, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2058, 2114, 2116, 2120, 2177, 2178, 2180, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNNNYNY : EFLTwoFivesTwoQuads.Tree := .leaf [[80, 129, 516, 82, 88, 772, 2177], [20, 514, 2049, 4104, 84, 148, 770, 1044], [144, 544, 1280, 2050, 1284, 2051, 2058, 2114], [7680, 3, 68, 264, 19, 131], [2352, 66, 640, 4097, 74, 644, 1090], [10, 33, 132, 1040, 266, 522, 1104, 2180], [24, 1025, 2052, 536, 1027, 1281, 2116, 4120], [96, 130, 520, 1028, 4112, 776, 2178, 4113], [257, 1088, 2056, 146, 530, 642, 656, 1092], [4544, 1026, 13, 1042], [1192, 18, 260, 577], [4134, 17, 768, 2112, 145, 1041, 2120], [72, 258, 528, 2176, 259, 532, 1282]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNNYNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNNYNY tree05NNNNNNNNNNNNNNNNNNNNNNNYNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNNYNY act05NNNNNNNNNNNNNNNNNNNNNNNYNY cover pass05NNNNNNNNNNNNNNNNNNNNNNNYNY

private def act05NNNNNNNNNNNNNNNNNNNNNNNYNN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 18, 20, 24, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 19, 25, 28, 74, 76, 82, 84, 88, 131, 133, 145, 146, 148, 259, 261, 265, 266, 268, 522, 524, 530, 532, 536, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1041, 1042, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNNYNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 20, 24, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 19, 28, 74, 76, 84, 88, 133, 148, 261, 265, 266, 268, 522, 524, 532, 536, 577, 642, 644, 656, 770, 772, 776, 1029, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2053, 2057, 2058, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNNNYNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4134, 24, 257, 2176, 88, 536, 1281], [9, 640, 1040, 2050, 265, 1044, 2114, 4105], [66, 516, 2056, 532, 644, 772, 1090, 2057], [7680, 96, 132, 264, 133, 148, 266], [72, 528, 1028, 4097, 74, 656, 1284, 2120], [2352, 68, 129, 514, 522, 1092], [1192, 5, 80, 768, 770, 2053], [520, 2112, 19, 776, 2116], [130, 260, 1088, 4104, 261, 642, 1104, 2178], [12, 33, 144, 1026, 76, 268, 524, 2060], [258, 2052, 4112, 577, 1282, 2180, 4120], [4544, 10, 544, 1025, 1029, 2058], [20, 1280, 2049, 28, 84, 2177]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNNYNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNNYNNY tree05NNNNNNNNNNNNNNNNNNNNNNNYNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNNYNNY act05NNNNNNNNNNNNNNNNNNNNNNNYNNY cover pass05NNNNNNNNNNNNNNNNNNNNNNNYNNY

private def act05NNNNNNNNNNNNNNNNNNNNNNNYNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 18, 20, 24, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 25, 28, 74, 76, 82, 84, 88, 131, 133, 145, 146, 148, 259, 261, 265, 266, 268, 522, 524, 530, 532, 536, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1041, 1042, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNNYNNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 17, 18, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 28, 74, 82, 131, 133, 145, 146, 259, 261, 265, 266, 522, 530, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1041, 1042, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4113]
private def tree05NNNNNNNNNNNNNNNNNNNNNNNYNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[72, 260, 640, 1026, 4112, 261, 2120], [1280, 2176, 4104, 577, 1282, 2180], [4134, 144, 264, 2112, 145, 776], [7680, 96, 257, 28, 259], [2352, 66, 132, 4097, 74, 644, 1090], [9, 130, 544, 1040, 2052, 265, 1104, 4105], [1192, 17, 68, 258, 770, 2116, 4113], [520, 1025, 2050, 1041, 1281, 2114, 2178], [10, 129, 528, 1088, 133, 266, 2058], [4544, 5, 514, 522, 1029], [33, 1028, 2056, 146, 530, 642, 656, 1092, 1284], [18, 768, 2049, 82, 1042, 2053, 2057, 2177], [3, 80, 516, 131, 772, 1027, 2051]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNNYNNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNNYNNNY tree05NNNNNNNNNNNNNNNNNNNNNNNYNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNNYNNNY act05NNNNNNNNNNNNNNNNNNNNNNNYNNNY cover pass05NNNNNNNNNNNNNNNNNNNNNNNYNNNY

private def act05NNNNNNNNNNNNNNNNNNNNNNNYNNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 18, 20, 24, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 25, 74, 76, 82, 84, 88, 131, 133, 145, 146, 148, 259, 261, 265, 266, 268, 522, 524, 530, 532, 536, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1041, 1042, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4113, 4120]
private def act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 10, 12, 18, 20, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 25, 74, 76, 82, 84, 131, 133, 146, 148, 259, 261, 266, 268, 522, 524, 530, 532, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1042, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2058, 2060, 2114, 2116, 2120, 2177, 2178, 2180]
private def tree05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[10, 20, 1025, 84, 148, 266, 522, 2058], [5, 18, 4104, 82, 133, 261, 530, 1029, 2053], [68, 544, 2050, 25, 1092, 2178], [7680, 96, 130, 264, 131, 146, 268], [2352, 12, 129, 1026, 524, 1090], [516, 2112, 259, 532, 644, 1027, 1282, 2120], [1192, 3, 80, 260, 772, 2051], [4544, 520, 1040, 2049, 1042, 1044], [4134, 144, 1280, 2056, 577], [257, 514, 2052, 4112, 642, 1281, 2060, 2116], [72, 258, 528, 2176, 76, 2177], [66, 640, 1028, 4097, 74, 656, 1284, 2114], [33, 132, 768, 1088, 770, 776, 1104, 2180]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY tree05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY cover pass05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY

private def act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 18, 20, 24, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 74, 76, 82, 84, 88, 131, 133, 145, 146, 148, 259, 261, 265, 266, 268, 522, 524, 530, 532, 536, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1041, 1042, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4113, 4120]
private def tree05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN : EFLTwoFivesTwoQuads.Tree := .split 74 (.leaf [[4134, 144, 257, 2112, 265, 656, 1281], [5, 544, 1040, 4104, 133, 261, 1042, 1104, 2053], [3, 12, 4112, 131, 259, 524, 1027, 2060], [7680, 80, 129, 264, 268], [2352, 130, 1028, 642, 1029, 1092], [9, 132, 258, 528, 1088, 2180, 4105], [18, 260, 2056, 146, 577, 1284], [96, 1280, 2049, 148, 532, 644, 2051, 2057], [17, 516, 74, 145, 772, 1041, 4113], [4544, 520, 1025, 2050, 536], [1192, 514, 2052, 4097, 530, 770], [20, 768, 2176, 84, 776, 1044, 2177, 2178], [24, 33, 68, 640, 1026, 1282, 2116, 4120]]) (.split 84 (.leaf [[33, 72, 130, 768, 1040, 772, 2120], [5, 66, 264, 133, 776, 1029, 2114], [7680, 10, 129, 84, 266], [144, 260, 2050, 577, 2058], [24, 1028, 131, 536, 1284, 2051, 2177, 2178, 4120], [17, 520, 1280, 2052, 145, 522, 4113], [1192, 257, 514, 2112, 4112, 261], [96, 132, 258, 4104, 259, 770, 1282, 2180], [4134, 640, 1025, 2056, 1041, 1281], [4544, 18, 544, 2049, 1042, 2053, 2057], [2352, 3, 516, 524, 644, 1027], [12, 1088, 4097, 146, 268, 530, 642, 656, 2060], [9, 528, 1026, 2176, 265, 1090, 4105]]) (.split 131 (.leaf [[2352, 5, 66, 520, 1029], [7680, 18, 82, 261, 265, 268], [4134, 264, 1088, 2049, 776, 1104], [1192, 516, 2050, 4097, 532, 772, 2114], [4544, 12, 33, 1040, 524, 1042, 2060], [24, 258, 2052, 88, 536, 1282, 2053, 2180, 4120], [10, 20, 148, 266, 577, 1044, 2058], [9, 96, 260, 528, 530, 656, 1284, 2057, 4105], [68, 768, 4112, 76, 131, 1092, 2116], [17, 640, 1026, 2056, 644, 1090, 4113], [72, 144, 257, 544, 1028, 2120], [132, 514, 1025, 2112, 522, 770, 1041], [80, 1280, 2176, 4104, 1281]]) (.split 261 (.leaf [[24, 1026, 2176, 88, 536, 1027, 1282, 2180, 4120], [4544, 544, 1040, 2049, 1042, 1044, 2057], [72, 768, 1028, 2050, 4112, 2051, 2178], [18, 33, 68, 264, 146, 530, 1092, 2116], [10, 144, 266, 577], [514, 2052, 4097, 522, 642, 770, 1104], [1192, 17, 258, 516, 2112, 4113], [4134, 129, 520, 1088, 145, 776, 2177], [3, 20, 96, 1280, 2056, 148, 532], [2352, 66, 640, 4104, 644, 1090, 4105], [528, 261, 656, 2058, 2114, 2120], [12, 130, 1025, 76, 524, 1041, 2060], [7680, 9, 80, 132, 82]]) (.split 524 (.leaf [[2112, 4097, 146, 530, 642, 1284], [4544, 5, 1026, 2053], [7680, 66, 132, 264, 82, 133], [1192, 18, 257, 2052, 2116], [17, 72, 260, 514, 145, 1041, 2120, 4113], [24, 258, 2176, 259, 770, 1282, 2180, 4120], [3, 20, 96, 768, 4104, 148, 1027, 2051], [544, 1040, 2049, 1042, 1044, 1104, 2057, 2177], [4134, 144, 1280, 2056, 577], [2352, 129, 1088, 524, 1090], [10, 33, 68, 640, 4112, 266, 1092, 2058], [80, 130, 1025, 88, 1029, 1281, 2178], [9, 528, 1028, 2050, 265, 656, 2114, 4105]]) (.split 530 (.leaf [[17, 264, 2050, 145, 268, 776, 1041, 2114, 4113], [12, 129, 544, 1026, 76, 1282, 2060], [10, 132, 1088, 4112, 133, 266, 644, 2058], [7680, 80, 257, 259, 265], [2352, 9, 68, 130, 1092, 4105], [1192, 258, 577], [4544, 5, 530, 1029, 2053], [66, 144, 260, 2056, 772, 1090, 2057], [24, 96, 516, 1280, 2176, 4097, 2178], [20, 33, 768, 2112, 148, 1044, 2120], [4134, 520, 1040, 2049, 1104, 2177], [3, 72, 640, 1028, 88, 1284, 2051], [1025, 2052, 4104, 1027, 1281, 2116, 2180, 4120]]) (.split 148 (.leaf [[10, 17, 1028, 266, 522, 1092, 2058, 4113], [33, 264, 1040, 2050, 268, 776, 2114, 2178], [9, 130, 260, 528, 1088, 2057, 4105], [2352, 12, 1026, 577], [3, 24, 68, 536, 1027, 2051, 4120], [520, 2112, 1281, 1282, 1284], [7680, 96, 257, 148, 259, 265], [4134, 80, 129, 768, 88, 1104, 2177], [514, 1280, 4097, 76, 642, 2060, 2116, 2120], [4544, 5, 18, 544, 2056, 1042], [72, 258, 1025, 2176, 770, 1029, 1041], [640, 2052, 4104, 82, 1090, 2053], [1192, 66, 516, 2049, 4112, 772]]) (.leaf [[4134, 72, 257, 528, 2176, 1281], [1192, 80, 514, 2052, 4097, 770], [10, 68, 129, 4112, 266, 522, 1092, 2177], [7680, 18, 264, 82, 146, 265, 268], [4544, 12, 544, 1026, 2049, 1042], [3, 24, 132, 88, 259, 536, 1027, 2180, 4120], [20, 96, 1280, 2050, 532, 2051, 2058, 2178], [5, 66, 768, 1040, 133, 776, 2053], [17, 260, 520, 2112, 145, 1041, 2114, 4113], [2352, 640, 1025, 4104, 642, 1029], [130, 1028, 2056, 577, 1044, 1284], [33, 144, 258, 76, 656, 1282, 2060, 2116, 2120], [9, 516, 1088, 644, 772, 1090, 1104, 2057, 4105]])))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN : fastAccepted act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN tree05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN = true := by decide +kernel
private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN) : Colourable 13 13 F :=
  fastAccepted_sound lin tree05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN cover pass05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 25 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNNYNNNN.filter (keepWith 13 25) = act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYNNNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNNYNNNN.filter (fun y => y != 25) = act05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYNNNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYNNN) : Colourable 13 13 F := by
  apply colorSplit lin 28 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNNYNNN.filter (keepWith 13 28) = act05NNNNNNNNNNNNNNNNNNNNNNNYNNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYNNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNNYNNN.filter (fun y => y != 28) = act05NNNNNNNNNNNNNNNNNNNNNNNYNNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYNNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYNN) : Colourable 13 13 F := by
  apply colorSplit lin 19 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNNYNN.filter (keepWith 13 19) = act05NNNNNNNNNNNNNNNNNNNNNNNYNNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYNNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNNYNN.filter (fun y => y != 19) = act05NNNNNNNNNNNNNNNNNNNNNNNYNNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYNNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNYN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act05NNNNNNNNNNNNNNNNNNNNNNNYN) : Colourable 13 13 F := by
  apply colorSplit lin 13 cover
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNNYN.filter (keepWith 13 13) = act05NNNNNNNNNNNNNNNNNNNNNNNYNY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYNY F lin
  · have h : act05NNNNNNNNNNNNNNNNNNNNNNNYN.filter (fun y => y != 13) = act05NNNNNNNNNNNNNNNNNNNNNNNYNN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYNN F lin

private theorem paint05NNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal) : Colourable 13 13 F := by
  apply colorSplit lin 26 cover
  · have h : Color05_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal.filter (keepWith 13 26) = act05NNNNNNNNNNNNNNNNNNNNNNNYY := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYY F lin
  · have h : Color05_0000_NNNNNNNNNNNNNNNNNNNNNNNYActiveInternal.filter (fun y => y != 26) = act05NNNNNNNNNNNNNNNNNNNNNNNYN := by decide +kernel
    rw [h]
    exact paint05NNNNNNNNNNNNNNNNNNNNNNNYN F lin


def Color05_0000_NNNNNNNNNNNNNNNNNNNNNNNYActive : List Nat := [4134, 1192, 2352, 4544, 7680, 3, 5, 9, 10, 12, 17, 18, 20, 24, 33, 66, 68, 72, 80, 96, 129, 130, 132, 144, 257, 258, 260, 264, 514, 516, 520, 528, 544, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4112, 13, 19, 25, 26, 28, 74, 76, 82, 84, 88, 131, 133, 145, 146, 148, 259, 261, 265, 266, 268, 522, 524, 530, 532, 536, 577, 642, 644, 656, 770, 772, 776, 1027, 1029, 1041, 1042, 1044, 1090, 1092, 1104, 1281, 1282, 1284, 2051, 2053, 2057, 2058, 2060, 2114, 2116, 2120, 2177, 2178, 2180, 4105, 4113, 4120]
theorem Color05_0000_NNNNNNNNNNNNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ Color05_0000_NNNNNNNNNNNNNNNNNNNNNNNYActive) : Colourable 13 13 F :=
  paint05NNNNNNNNNNNNNNNNNNNNNNNY F lin cover

end EFLFiveAnchors
