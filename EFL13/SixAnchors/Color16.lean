module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data16
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def act16Y : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 6, 9, 10, 18, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4098, 4104, 4128, 26, 38, 70, 82, 262, 265, 266, 518, 530, 656, 769, 770, 772, 774, 1042, 1057, 1058, 1089, 1090, 1104, 1106, 1281, 1282, 2116, 4106, 4117, 4130]
private def tree16Y : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 1280], [1164, 2352, 513, 4098], [160, 258, 2112, 266, 770, 1282, 4117], [4544, 18, 36, 26, 530, 1042], [7680, 33, 66, 264, 70, 82], [6, 24, 65, 38, 262, 518, 774, 1089], [768, 1026, 4104, 769, 772, 1058, 1090, 1106], [528, 1025, 2052, 656, 1281, 2116, 4106, 4130], [9, 34, 516, 1088, 265, 1104], [10, 80, 260, 640, 1056, 1057], [68, 144, 257, 514, 2056, 4128], [1040], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16Y : fastAccepted act16Y tree16Y = true := by decide +kernel
private theorem paint16Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16Y) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16Y act16Y cover pass16Y

private def act16N : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 85, 86, 261, 262, 265, 266, 517, 518, 529, 530, 532, 533, 534, 656, 769, 770, 772, 773, 774, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4118, 4120, 4121, 4122, 4129, 4130, 4132, 4133, 4134]
private def act16NY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 9, 10, 17, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4104, 4128, 25, 37, 69, 81, 261, 265, 266, 517, 529, 656, 769, 770, 772, 773, 1041, 1057, 1058, 1089, 1090, 1104, 1105, 1281, 1282, 2116, 4105, 4118, 4129]
private def tree16NY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 260, 1040], [1164, 2352, 514, 4097], [160, 257, 2112, 265, 769, 1281, 4118], [4544, 17, 36, 25, 529, 1041], [7680, 34, 65, 264, 69, 81], [5, 24, 66, 37, 261, 517, 773, 1090], [768, 1025, 4104, 770, 772, 1057, 1089, 1105], [68, 258, 528, 656, 1282, 2116, 4105, 4129], [10, 33, 516, 1088, 266, 1104], [9, 80, 640, 1056, 2052, 1058], [144, 513, 1280, 2056, 4128], [1026], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NY : fastAccepted act16NY tree16NY = true := by decide +kernel
private theorem paint16NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NY act16NY cover pass16NY

private def act16NN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 85, 86, 261, 262, 265, 266, 517, 518, 529, 530, 532, 533, 534, 656, 769, 770, 772, 773, 774, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4122, 4129, 4130, 4132, 4133, 4134]
private def act16NNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 6, 9, 10, 18, 24, 33, 34, 36, 66, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 26, 38, 85, 262, 265, 266, 518, 530, 656, 769, 770, 772, 774, 1042, 1057, 1058, 1090, 1281, 1282, 4102, 4105, 4106, 4114, 4120, 4122, 4129, 4130, 4132, 4134]
private def tree16NNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 1280, 4100], [1164, 2352, 514, 4097], [7680, 10, 160, 85, 266], [4544, 6, 513, 1040, 2056, 38], [9, 144, 1056, 2112, 262, 518, 770, 772, 774, 4105], [18, 33, 260, 26, 530, 1042, 4114, 4122], [264, 528, 1026, 4128, 656, 1090, 4129, 4132], [768, 1088, 4098, 769, 4102, 4106, 4130, 4134], [34, 257, 516, 4112, 265, 1058], [24, 36, 258, 640, 1282, 4120], [66, 1025, 2052, 4104, 1057, 1281], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNY : fastAccepted act16NNY tree16NNY = true := by decide +kernel
private theorem paint16NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNY act16NNY cover pass16NNY

private def act16NNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 86, 261, 262, 265, 266, 517, 518, 529, 530, 532, 533, 534, 656, 769, 770, 772, 773, 774, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4122, 4129, 4130, 4132, 4133, 4134]
private def act16NNNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 9, 10, 17, 24, 33, 34, 36, 65, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 25, 37, 86, 261, 265, 266, 517, 529, 656, 769, 770, 772, 773, 1041, 1057, 1058, 1089, 1281, 1282, 4101, 4105, 4106, 4113, 4120, 4121, 4129, 4130, 4132, 4133]
private def tree16NNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 1280, 4100], [1164, 2352, 513, 4098], [7680, 9, 160, 86, 265], [4544, 5, 514, 1040, 2056, 37], [10, 144, 1056, 2112, 261, 517, 769, 772, 773, 4106], [17, 34, 260, 25, 529, 1041, 4113, 4121], [264, 528, 1025, 4128, 656, 1089, 4130, 4132], [768, 1088, 4097, 770, 4101, 4105, 4129, 4133], [33, 258, 516, 4112, 266, 1057], [24, 36, 257, 640, 1281, 4120], [65, 1026, 2052, 4104, 1058, 1282], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNY : fastAccepted act16NNNY tree16NNNY = true := by decide +kernel
private theorem paint16NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNY act16NNNY cover pass16NNNY

private def act16NNNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 261, 262, 265, 266, 517, 518, 529, 530, 532, 533, 534, 656, 769, 770, 772, 773, 774, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4122, 4129, 4130, 4132, 4133, 4134]
private def act16NNNNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 6, 9, 10, 18, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 514, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 26, 38, 70, 82, 262, 265, 266, 533, 770, 1042, 1057, 1058, 1089, 1090, 1104, 1106, 1281, 1282, 2116, 4102, 4105, 4106, 4114, 4120, 4122, 4129, 4130, 4132, 4134]
private def tree16NNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 1280, 4112], [1164, 2352, 66, 4097], [4544, 34, 2056, 533, 1058], [7680, 18, 65, 160, 260, 26], [33, 264, 640, 2052, 82, 1042, 1090, 1104, 1106, 4129], [6, 9, 1040, 38, 70, 262, 4102, 4134], [68, 258, 4104, 770, 1282, 2116, 4105, 4120], [768, 1088, 4098, 1089, 4106, 4114, 4122, 4130], [10, 80, 1056, 4100, 266, 1057], [36, 144, 257, 1026, 2112, 265, 4132], [24, 514, 1025, 4128, 1281], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNNY : fastAccepted act16NNNNY tree16NNNNY = true := by decide +kernel
private theorem paint16NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNNY act16NNNNY cover pass16NNNNY

private def act16NNNNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 261, 262, 265, 266, 517, 518, 529, 530, 532, 534, 656, 769, 770, 772, 773, 774, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4122, 4129, 4130, 4132, 4133, 4134]
private def act16NNNNNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 9, 10, 17, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 25, 37, 69, 81, 261, 265, 266, 534, 769, 1041, 1057, 1058, 1089, 1090, 1104, 1105, 1281, 1282, 2116, 4101, 4105, 4106, 4113, 4120, 4121, 4129, 4130, 4132, 4133]
private def tree16NNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 1280, 4112], [1164, 2352, 65, 4098], [4544, 33, 2056, 534, 1057], [7680, 17, 66, 160, 260, 25], [34, 264, 640, 2052, 81, 1041, 1089, 1104, 1105, 4130], [5, 10, 1040, 37, 69, 261, 4101, 4133], [68, 257, 4104, 769, 1281, 2116, 4106, 4120], [768, 1088, 4097, 1090, 4105, 4113, 4121, 4129], [9, 80, 1056, 4100, 265, 1058], [36, 144, 258, 1025, 2112, 266, 4132], [24, 513, 1026, 4128, 1282], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNNNY : fastAccepted act16NNNNNY tree16NNNNNY = true := by decide +kernel
private theorem paint16NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNNNY act16NNNNNY cover pass16NNNNNY

private def act16NNNNNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 21, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 261, 262, 265, 266, 517, 518, 529, 530, 532, 656, 769, 770, 772, 773, 774, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4122, 4129, 4130, 4132, 4133, 4134]
private def act16NNNNNNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 6, 9, 10, 18, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 21, 26, 38, 70, 82, 262, 265, 266, 518, 530, 656, 769, 770, 772, 774, 1042, 1057, 1058, 1089, 1090, 1104, 1106, 1281, 1282, 2116, 4102, 4105, 4106, 4114, 4120, 4122, 4129, 4130, 4132, 4134]
private def tree16NNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 260, 4112], [1164, 2352, 65, 4098], [4544, 10, 1056, 21], [7680, 18, 33, 26, 82], [514, 1025, 4104, 518, 530, 770, 774, 1057, 1089], [513, 1026, 2056, 4100, 1042, 1058, 1090, 1106, 1282], [160, 768, 1088, 769, 772, 4106, 4114, 4120, 4122], [6, 9, 528, 38, 70, 262, 656, 4102, 4134], [80, 258, 640, 4128, 266, 1104, 4129, 4132], [24, 34, 68, 257, 1281, 2116, 4130], [36, 264, 1040, 2112, 265], [66, 144, 516, 1280, 4097, 4105], [2052]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNNNNY : fastAccepted act16NNNNNNY tree16NNNNNNY = true := by decide +kernel
private theorem paint16NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNNNNY act16NNNNNNY cover pass16NNNNNNY

private def act16NNNNNNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 261, 262, 265, 266, 517, 518, 529, 530, 532, 656, 769, 770, 772, 773, 774, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4122, 4129, 4130, 4132, 4133, 4134]
private def act16NNNNNNNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 17, 20, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4100, 4128, 37, 38, 69, 70, 81, 84, 261, 262, 265, 517, 518, 529, 532, 656, 769, 770, 772, 773, 774, 1041, 1057, 1058, 1089, 1090, 1104, 1105, 1281, 1282, 2116, 4101, 4122, 4129, 4132, 4133]
private def tree16NNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 20, 1280], [1164, 2352, 65, 514], [4544, 516, 1056, 2056, 517, 518, 532], [7680, 66, 144, 257, 70, 265], [160, 1025, 2052, 1089, 1281, 4122], [5, 528, 1026, 37, 69, 261, 656, 4101, 4133], [17, 260, 4128, 81, 262, 772, 774, 1041, 1105], [33, 68, 258, 84, 770, 1282, 2116, 4129], [34, 513, 2112, 529, 769, 773, 1058], [6, 264, 640, 1040, 4097, 38, 1104], [9, 36, 768, 1088, 1090, 4132], [80, 4100, 1057], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNNNNNY : fastAccepted act16NNNNNNNY tree16NNNNNNNY = true := by decide +kernel
private theorem paint16NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNNNNNY act16NNNNNNNY cover pass16NNNNNNNY

private def act16NNNNNNNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 261, 262, 265, 266, 517, 518, 529, 530, 532, 656, 769, 770, 772, 773, 774, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4129, 4130, 4132, 4133, 4134]
private def act16NNNNNNNNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 264, 513, 528, 640, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 37, 69, 81, 82, 84, 265, 529, 656, 774, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 2116, 4101, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4129, 4130, 4132, 4133]
private def tree16NNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 20, 1280, 4116], [1164, 2352, 65, 4098], [4544, 528, 1056, 2056, 529, 1058], [7680, 80, 160, 264, 81, 82, 84], [17, 25, 774, 1041, 1105, 4113, 4121], [18, 33, 640, 26, 37, 1042, 1106, 4129, 4133], [1025, 2052, 4112, 1057, 1089, 1281, 4114, 4120], [9, 66, 144, 4100, 265, 656, 1090, 4132], [5, 24, 4128, 69, 4130], [10, 36, 257, 1040, 1104, 4106], [34, 1088, 4097, 4101, 4105], [68, 513, 1026, 4104, 2116], [2112]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNNNNNNY : fastAccepted act16NNNNNNNNY tree16NNNNNNNNY = true := by decide +kernel
private theorem paint16NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNNNNNNY act16NNNNNNNNY cover pass16NNNNNNNNY

private def act16NNNNNNNNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 261, 262, 265, 266, 517, 518, 529, 530, 532, 656, 769, 770, 772, 773, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4129, 4130, 4132, 4133, 4134]
private def act16NNNNNNNNNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 6, 9, 10, 17, 18, 20, 24, 34, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4098, 4104, 4112, 22, 25, 26, 70, 81, 82, 84, 262, 265, 266, 518, 529, 530, 532, 656, 769, 770, 772, 1041, 1042, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4106, 4114, 4120, 4133]
private def tree16NNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 20, 1280], [1164, 2352, 66, 513], [4544, 17, 34, 2052, 25, 529, 1058], [7680, 6, 24, 160, 70, 262], [528, 1026, 2056, 656, 1090, 1282, 4133], [18, 264, 22, 82, 265, 530, 1042, 1106, 4114], [80, 768, 4104, 81, 84, 770, 1104, 1105], [68, 257, 26, 769, 1281, 2116, 4106, 4120], [258, 516, 1025, 266, 532, 1089], [10, 260, 640, 1040, 2112, 1041], [9, 514, 1088, 4112, 518], [65, 144, 1056, 4098, 772], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNNNNNNNY : fastAccepted act16NNNNNNNNNY tree16NNNNNNNNNY = true := by decide +kernel
private theorem paint16NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNNNNNNNY act16NNNNNNNNNY cover pass16NNNNNNNNNY

private def act16NNNNNNNNNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 261, 262, 265, 266, 517, 518, 529, 530, 532, 656, 769, 770, 772, 773, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1105, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4129, 4130, 4132, 4134]
private def act16NNNNNNNNNNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 18, 20, 24, 33, 34, 36, 66, 68, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1026, 1056, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 22, 26, 37, 38, 70, 261, 262, 265, 266, 517, 518, 530, 532, 656, 769, 770, 772, 773, 1058, 1105, 1282, 2116, 4101, 4102, 4105, 4106, 4114, 4116, 4120, 4129, 4130, 4132, 4134]
private def tree16NNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 1280, 4100, 4116], [1164, 2352, 66, 513], [4544, 10, 33, 516, 532], [7680, 6, 9, 22, 38, 70, 262], [768, 4098, 1105, 4102, 4106, 4130, 4134], [18, 160, 257, 2112, 26, 261, 769, 773, 4114], [36, 258, 528, 37, 266, 656, 1282, 4132], [514, 1056, 4104, 518, 530, 770, 4105], [5, 24, 34, 517, 1058, 4101], [144, 264, 1026, 2052, 4128, 265, 2116], [260, 4112, 772, 4120], [68, 640, 2056, 4097, 4129], [20]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNNNNNNNNY : fastAccepted act16NNNNNNNNNNY tree16NNNNNNNNNNY = true := by decide +kernel
private theorem paint16NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNNNNNNNNY act16NNNNNNNNNNY cover pass16NNNNNNNNNNY

private def act16NNNNNNNNNNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 26, 37, 38, 69, 70, 81, 82, 84, 261, 262, 265, 266, 517, 518, 529, 530, 532, 656, 769, 770, 772, 773, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4129, 4130, 4132, 4134]
private def act16NNNNNNNNNNNY : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 9, 10, 17, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 22, 25, 37, 69, 81, 261, 265, 266, 517, 529, 656, 769, 770, 772, 773, 1041, 1057, 1058, 1089, 1090, 1104, 1281, 1282, 2116, 4101, 4105, 4106, 4113, 4120, 4121, 4129, 4130, 4132]
private def tree16NNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[2179, 616, 1280, 4112], [1164, 2352, 65, 514], [4544, 33, 2056, 22, 1057], [7680, 17, 36, 258, 25, 81], [160, 260, 513, 1088, 4104, 529, 773, 4106], [66, 516, 4097, 772, 1090, 4105, 4113, 4121, 4129], [10, 640, 1025, 4100, 1041, 1089, 1281, 4132], [9, 1040, 2052, 4128, 265, 1104, 4130], [5, 144, 37, 69, 266, 770, 1282, 4101], [257, 528, 1056, 2112, 4098, 261, 656], [24, 34, 68, 768, 769, 1058, 2116, 4120], [80, 264, 1026, 517], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNNNNNNNNNY : fastAccepted act16NNNNNNNNNNNY tree16NNNNNNNNNNNY = true := by decide +kernel
private theorem paint16NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNNNNNNNNNY act16NNNNNNNNNNNY cover pass16NNNNNNNNNNNY

private def act16NNNNNNNNNNNN : List Nat := [2179, 616, 1164, 2352, 4544, 7680, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 65, 66, 68, 80, 144, 160, 257, 258, 260, 264, 513, 514, 516, 528, 640, 768, 1025, 1026, 1040, 1056, 1088, 1280, 2052, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 25, 26, 37, 38, 69, 70, 81, 82, 84, 261, 262, 265, 266, 517, 518, 529, 530, 532, 656, 769, 770, 772, 773, 1041, 1042, 1057, 1058, 1089, 1090, 1104, 1106, 1281, 1282, 2116, 4101, 4102, 4105, 4106, 4113, 4114, 4116, 4120, 4121, 4129, 4130, 4132, 4134]
private def tree16NNNNNNNNNNNN : EFLTwoFivesTwoQuads.Tree := .split 773 (.leaf [[2179, 616, 1280, 4112, 4116], [1164, 2352, 66, 4097], [4544, 36, 514, 1025, 2056, 530], [7680, 34, 80, 264, 81, 84], [18, 160, 26, 82, 773, 1042, 1106, 4114], [65, 144, 4098, 656, 1089, 4102, 4106, 4130, 4134], [6, 17, 640, 25, 38, 70, 1041, 4113, 4121], [9, 20, 1026, 1058, 1090, 1282, 4105], [10, 1088, 4128, 266, 1104, 4129, 4132], [33, 68, 258, 1040, 4104, 2116], [24, 1056, 2052, 1057, 4120], [528, 2112, 4100], []]) (.split 1106 (.leaf [[2179, 616, 20, 1280, 4116], [1164, 2352, 65, 4098], [4544, 33, 516, 2056, 518, 532, 1057], [7680, 5, 24, 34, 69, 261], [264, 513, 4128, 517, 1106], [258, 640, 2112, 4097, 4101, 4105, 4113, 4121, 4129], [144, 257, 38, 265, 769, 1281, 4102, 4130, 4132, 4134], [36, 768, 4104, 37, 4106, 4120], [6, 17, 1056, 25, 262, 529], [9, 160, 260, 4112, 772], [10, 528, 1025, 2052, 266, 656, 2116], [68, 514, 770], [4100]]) (.split 4121 (.leaf [[2179, 616, 1280, 4100], [1164, 2352, 65, 514], [4544, 20, 1056, 2056, 532, 1057, 1058], [7680, 33, 264, 70, 82, 84], [160, 1088, 262, 518, 770, 772, 4121], [6, 528, 1025, 38, 656, 1089, 1281, 4102, 4134], [18, 68, 4128, 69, 530, 1042, 2116], [5, 66, 144, 37, 261, 517, 1090], [36, 258, 513, 2112, 266, 1282, 4132], [34, 257, 516, 1040, 1104, 4130], [10, 80, 260, 640], [768, 2052, 4098, 769], [1026]]) (.split 4134 (.leaf [[2179, 20, 1280, 4104, 84, 532], [1164, 2352, 65, 514], [4544, 9, 18, 2052, 530, 1042], [7680, 80, 160, 257, 82, 261, 265], [17, 25, 81, 529, 1041, 4134], [616, 1026, 4112, 1282, 4113], [66, 260, 640, 1090, 4105, 4120], [5, 144, 264, 1056, 69, 266, 517], [10, 528, 1025, 656, 1057, 1089, 1281], [24, 68, 513, 26, 769, 2116], [768, 1040, 2056, 4097, 770, 772, 1104], [33, 258, 516, 1088], [2112]]) (.split 4101 (.leaf [[2352, 640, 1026, 1090, 4101], [2179, 616, 20, 1280], [7680, 6, 80, 38, 81, 262], [4544, 514, 1040, 2056, 518, 1041], [1164, 18, 33, 82, 530, 4114], [24, 36, 65, 258, 770, 1282, 4120], [9, 34, 528, 2112, 265, 532, 656, 1058, 4130], [160, 768, 4104, 769, 772, 1042, 1104], [66, 264, 513, 1056, 4112, 70], [10, 516, 1025, 26, 266, 1057, 1089, 4106], [68, 257, 4098, 84, 1281, 2116], [144, 260, 1088, 4128], [17, 2052, 25, 529]]) (.split 4114 (.leaf [[2179, 616, 260, 1040], [1164, 2352, 65, 514], [4544, 24, 513, 1026, 517, 1058], [7680, 5, 10, 144, 37, 69, 261], [36, 640, 1025, 2056, 38, 1041, 1089, 1281, 4132], [9, 66, 160, 768, 25, 70, 1090, 4105], [20, 33, 1280, 84, 532, 1282, 4129], [68, 264, 528, 4128, 266, 529, 656, 2116], [257, 1088, 2052, 265, 769, 4114], [6, 17, 1056, 4104, 81, 262, 518], [34, 80, 516, 4097, 772, 1104], [258, 2112, 4100, 770, 1057], []]) (.split 70 (.leaf [[1164, 2352, 514, 4097], [2179, 616, 20, 1280, 4116], [7680, 34, 65, 260, 81], [4544, 17, 36, 25, 529, 1041], [768, 1056, 4112, 70, 4113, 4120], [160, 513, 1040, 4104, 517, 769, 1104, 4106], [257, 528, 2056, 4128, 261, 530, 656, 1281], [18, 33, 640, 2112, 26, 37, 1042, 4129], [5, 24, 1026, 1058, 1282], [9, 516, 1088, 532, 772, 4105], [144, 258, 1025, 4100, 266, 770, 1057, 1089], [80, 264, 2052, 4098, 265, 4130], [10, 4132]]) (.leaf [[2179, 616, 260, 1040], [1164, 2352, 66, 513], [7680, 65, 160, 264, 69, 81, 266], [4544, 10, 17, 36, 529, 1041], [6, 1088, 4112, 38, 262, 518, 4113, 4120], [80, 257, 4128, 82, 261, 265, 769, 1104], [528, 1025, 2056, 656, 1089, 1281, 4102, 4130, 4132], [18, 68, 4097, 26, 530, 1042, 2116, 4129], [5, 144, 258, 2112, 4104, 37, 517, 1282], [9, 20, 514, 1056, 84, 770, 4116], [33, 516, 4098, 532, 772, 1057, 4106], [24, 768, 1026, 4100, 25, 1058, 1090], [34, 640, 1280, 2052, 4105]])))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass16NNNNNNNNNNNN : fastAccepted act16NNNNNNNNNNNN tree16NNNNNNNNNNNN = true := by decide +kernel
private theorem paint16NNNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNNNNNN) : Colourable 13 13 F :=
  fastAccepted_sound lin tree16NNNNNNNNNNNN act16NNNNNNNNNNNN cover pass16NNNNNNNNNNNN

private theorem paint16NNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 22 cover
  · have h : act16NNNNNNNNNNN.filter (keepWith 13 22) = act16NNNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint16NNNNNNNNNNNY F lin
  · have h : act16NNNNNNNNNNN.filter (fun y => y != 22) = act16NNNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint16NNNNNNNNNNNN F lin

private theorem paint16NNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 1105 cover
  · have h : act16NNNNNNNNNN.filter (keepWith 13 1105) = act16NNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint16NNNNNNNNNNY F lin
  · have h : act16NNNNNNNNNN.filter (fun y => y != 1105) = act16NNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint16NNNNNNNNNNN F lin

private theorem paint16NNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 4133 cover
  · have h : act16NNNNNNNNN.filter (keepWith 13 4133) = act16NNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint16NNNNNNNNNY F lin
  · have h : act16NNNNNNNNN.filter (fun y => y != 4133) = act16NNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint16NNNNNNNNNN F lin

private theorem paint16NNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 774 cover
  · have h : act16NNNNNNNN.filter (keepWith 13 774) = act16NNNNNNNNY := by decide +kernel
    rw [h]
    exact paint16NNNNNNNNY F lin
  · have h : act16NNNNNNNN.filter (fun y => y != 774) = act16NNNNNNNNN := by decide +kernel
    rw [h]
    exact paint16NNNNNNNNN F lin

private theorem paint16NNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 4122 cover
  · have h : act16NNNNNNN.filter (keepWith 13 4122) = act16NNNNNNNY := by decide +kernel
    rw [h]
    exact paint16NNNNNNNY F lin
  · have h : act16NNNNNNN.filter (fun y => y != 4122) = act16NNNNNNNN := by decide +kernel
    rw [h]
    exact paint16NNNNNNNN F lin

private theorem paint16NNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 21 cover
  · have h : act16NNNNNN.filter (keepWith 13 21) = act16NNNNNNY := by decide +kernel
    rw [h]
    exact paint16NNNNNNY F lin
  · have h : act16NNNNNN.filter (fun y => y != 21) = act16NNNNNNN := by decide +kernel
    rw [h]
    exact paint16NNNNNNN F lin

private theorem paint16NNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 534 cover
  · have h : act16NNNNN.filter (keepWith 13 534) = act16NNNNNY := by decide +kernel
    rw [h]
    exact paint16NNNNNY F lin
  · have h : act16NNNNN.filter (fun y => y != 534) = act16NNNNNN := by decide +kernel
    rw [h]
    exact paint16NNNNNN F lin

private theorem paint16NNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNNN) : Colourable 13 13 F := by
  apply colorSplit lin 533 cover
  · have h : act16NNNN.filter (keepWith 13 533) = act16NNNNY := by decide +kernel
    rw [h]
    exact paint16NNNNY F lin
  · have h : act16NNNN.filter (fun y => y != 533) = act16NNNNN := by decide +kernel
    rw [h]
    exact paint16NNNNN F lin

private theorem paint16NNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NNN) : Colourable 13 13 F := by
  apply colorSplit lin 86 cover
  · have h : act16NNN.filter (keepWith 13 86) = act16NNNY := by decide +kernel
    rw [h]
    exact paint16NNNY F lin
  · have h : act16NNN.filter (fun y => y != 86) = act16NNNN := by decide +kernel
    rw [h]
    exact paint16NNNN F lin

private theorem paint16NN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16NN) : Colourable 13 13 F := by
  apply colorSplit lin 85 cover
  · have h : act16NN.filter (keepWith 13 85) = act16NNY := by decide +kernel
    rw [h]
    exact paint16NNY F lin
  · have h : act16NN.filter (fun y => y != 85) = act16NNN := by decide +kernel
    rw [h]
    exact paint16NNN F lin

private theorem paint16N (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act16N) : Colourable 13 13 F := by
  apply colorSplit lin 4118 cover
  · have h : act16N.filter (keepWith 13 4118) = act16NY := by decide +kernel
    rw [h]
    exact paint16NY F lin
  · have h : act16N.filter (fun y => y != 4118) = act16NN := by decide +kernel
    rw [h]
    exact paint16NN F lin

private theorem paint16 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active16) : Colourable 13 13 F := by
  apply colorSplit lin 4117 cover
  · have h : active16.filter (keepWith 13 4117) = act16Y := by decide +kernel
    rw [h]
    exact paint16Y F lin
  · have h : active16.filter (fun y => y != 4117) = act16N := by decide +kernel
    rw [h]
    exact paint16N F lin

theorem rootColor16 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active16) : Colourable 13 13 F :=
  paint16 F lin cover

end EFLSixAnchors
