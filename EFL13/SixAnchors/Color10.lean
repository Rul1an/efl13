module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data10
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def act10Y : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 6, 10, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 258, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 74, 88, 134, 148, 269, 522, 536, 641, 642, 656, 770, 1030, 1044, 1089, 1090, 1104, 1282, 2054, 2058, 2113, 2114, 2120, 2122, 2177, 2178, 2180, 2182]
private def tree10Y : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 1280, 2056], [7680, 66, 144, 269], [4544, 6, 520, 1040, 2049], [2352, 10, 132, 1025, 74, 522], [20, 513, 4128, 148, 1044, 2058, 2114, 2120, 2122], [1192, 514, 2112, 4100, 770, 2113], [33, 528, 1026, 2052, 536, 656, 1090, 1282], [130, 1088, 4104, 134, 642, 1089, 1104, 2178, 2182], [72, 129, 768, 1028, 88, 1030, 2177], [80, 640, 2050, 641, 2054], [24, 34, 65, 2176, 2180], [258], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10Y : fastAccepted act10Y tree10Y = true := by decide +kernel
private theorem paint10Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10Y) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10Y act10Y cover pass10Y

private def act10N : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 270, 521, 522, 536, 641, 642, 656, 769, 770, 776, 777, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2061, 2062, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 2181, 2182, 4108]
private def act10NY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 9, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 73, 88, 133, 148, 270, 521, 536, 641, 642, 656, 769, 1029, 1044, 1089, 1090, 1104, 1281, 2053, 2057, 2113, 2114, 2120, 2121, 2177, 2178, 2180, 2181]
private def tree10NY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 1280, 2056], [7680, 65, 144, 270], [4544, 5, 520, 1040, 2050], [2352, 9, 132, 1026, 73, 521], [20, 514, 4128, 148, 1044, 2057, 2113, 2120, 2121], [1192, 513, 2112, 4100, 769, 2114], [34, 528, 1025, 2052, 536, 656, 1089, 1281], [129, 1088, 4104, 133, 641, 1090, 1104, 2177, 2181], [72, 130, 768, 1028, 88, 1029, 2178], [80, 640, 2049, 642, 2053], [24, 33, 66, 2176, 2180], [257], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NY : fastAccepted act10NY tree10NY = true := by decide +kernel
private theorem paint10NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NY act10NY cover pass10NY

private def act10NN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 777, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2061, 2062, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 2181, 2182, 4108]
private def act10NNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 6, 10, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2050, 2112, 2176, 4100, 4104, 4128, 74, 88, 134, 148, 262, 266, 522, 536, 641, 642, 656, 769, 770, 776, 778, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1286, 2061, 2114, 2178]
private def tree10NNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 264, 2176], [4544, 514, 1040, 2061], [7680, 6, 72, 144, 257], [2352, 10, 129, 1028, 74, 522], [20, 65, 4128, 148, 266, 770, 776, 778, 1044], [1192, 66, 768, 4100, 769, 2114], [33, 80, 130, 260, 88, 642, 1104, 2178], [640, 1026, 4104, 641, 656, 1030, 1090, 1282, 1286], [132, 520, 1025, 2112, 134, 536, 1281], [258, 528, 1088, 262, 1089], [24, 34, 513, 1280, 1284], [2050], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNY : fastAccepted act10NNY tree10NNY = true := by decide +kernel
private theorem paint10NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNY act10NNY cover pass10NNY

private def act10NNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 777, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2062, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 2181, 2182, 4108]
private def act10NNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 9, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2112, 2176, 4100, 4104, 4128, 73, 88, 133, 148, 261, 265, 521, 536, 641, 642, 656, 769, 770, 776, 777, 1029, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 2062, 2113, 2177]
private def tree10NNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 264, 2176], [4544, 513, 1040, 2062], [7680, 5, 72, 144, 258], [2352, 9, 130, 1028, 73, 521], [20, 66, 4128, 148, 265, 769, 776, 777, 1044], [1192, 65, 768, 4100, 770, 2113], [34, 80, 129, 260, 88, 641, 1104, 2177], [640, 1025, 4104, 642, 656, 1029, 1089, 1281, 1285], [132, 520, 1026, 2112, 133, 536, 1282], [257, 528, 1088, 261, 1090], [24, 33, 514, 1280, 1284], [2049], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNY : fastAccepted act10NNNY tree10NNNY = true := by decide +kernel
private theorem paint10NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNY act10NNNY cover pass10NNNY

private def act10NNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 777, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 2181, 2182, 4108]
private def act10NNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 258, 260, 514, 528, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 14, 28, 74, 88, 133, 134, 148, 262, 642, 656, 777, 1029, 1030, 1044, 1089, 1090, 1104, 1282, 1284, 1286, 2053, 2054, 2058, 2060, 2113, 2114, 2120, 2122, 2177, 2178, 2180, 2181, 2182, 4108]
private def tree10NNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 1280, 2176], [7680, 20, 33, 66, 28, 148], [4544, 1028, 2056, 1029, 1030, 1044], [2352, 12, 130, 1025, 642, 1089, 4108], [80, 4128, 134, 777, 1104, 2054, 2178, 2180, 2182], [6, 144, 2112, 14, 262, 656, 1286, 2113], [528, 1088, 2052, 1090, 2053, 2060, 2181], [10, 132, 1040, 74, 133, 2058, 2122], [1192, 5, 2050, 2114], [260, 514, 2049, 4104, 1284, 2177], [34, 72, 129, 4100, 88, 2120], [24, 65, 258, 640, 1282], [1026]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNY : fastAccepted act10NNNNY tree10NNNNY = true := by decide +kernel
private theorem paint10NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNY act10NNNNY cover pass10NNNNY

private def act10NNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 1286, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 2181, 2182, 4108]
private def act10NNNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 264, 513, 514, 520, 528, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 28, 73, 74, 88, 133, 148, 265, 521, 522, 536, 641, 642, 656, 769, 776, 1089, 1104, 1286, 2053, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 2181, 4108]
private def tree10NNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 1192, 768, 2052], [7680, 24, 34, 129, 28, 88], [4544, 528, 13, 2053, 2057, 2060], [2352, 12, 65, 130, 642, 1089, 4108], [9, 144, 4128, 73, 521, 1286, 2121], [20, 66, 513, 74, 641, 769, 2114, 2122], [520, 1088, 2176, 522, 536, 776, 2177, 2180, 2181], [612, 264, 1040, 2050, 265, 2178], [10, 640, 2049, 4100, 656, 2113], [5, 80, 2056, 133, 1104, 2058], [72, 132, 514, 1025, 148, 2120], [33, 2112, 4104], [257]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNY : fastAccepted act10NNNNNY tree10NNNNNY = true := by decide +kernel
private theorem paint10NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNY act10NNNNNY cover pass10NNNNNY

private def act10NNNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2122, 2177, 2178, 2180, 2181, 2182, 4108]
private def act10NNNNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 12, 20, 24, 33, 34, 65, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2052, 2176, 4100, 4104, 4128, 13, 28, 133, 134, 148, 261, 262, 265, 268, 521, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1104, 1281, 1282, 1284, 1285, 2053, 2122, 2177, 2180, 2181, 4108]
private def tree10NNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 264, 2176], [4544, 20, 514, 2049, 28, 1044], [7680, 34, 144, 13, 261, 265, 268], [2352, 9, 1028, 521, 1030], [528, 4128, 656, 1029, 1281, 1284, 1285, 2122], [132, 768, 1088, 133, 134, 148, 776, 2180, 2181], [1192, 6, 80, 513, 769], [129, 260, 1040, 4104, 262, 641, 1104, 2177], [5, 520, 1280, 536, 1282, 2053], [12, 258, 1025, 770, 1089, 4108], [24, 65, 640, 1026, 4100], [33, 130, 2052, 642], [257]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNNY : fastAccepted act10NNNNNNY tree10NNNNNNY = true := by decide +kernel
private theorem paint10NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNNY act10NNNNNNY cover pass10NNNNNNY

private def act10NNNNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2177, 2178, 2180, 2181, 2182, 4108]
private def act10NNNNNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 130, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2050, 2056, 2112, 4100, 4104, 4128, 14, 28, 73, 74, 88, 262, 265, 266, 268, 521, 522, 536, 642, 656, 769, 770, 776, 778, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2058, 2114, 2120, 2181, 4108]
private def tree10NNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 264], [4544, 24, 34, 1025, 28, 536], [7680, 80, 265, 266, 268], [2352, 10, 14, 74, 522], [520, 1040, 4128, 776, 778, 1104, 2181], [1192, 20, 66, 768, 769, 2114], [528, 1280, 2056, 4100, 656, 1281, 2058, 2120], [9, 144, 1026, 521, 1030, 1090, 1282], [12, 65, 258, 770, 1089, 4108], [6, 72, 640, 73, 88, 262], [33, 514, 1028, 2112, 4104, 642, 1044, 1284], [130, 260, 513, 1088], [257, 2050]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNNNY : fastAccepted act10NNNNNNNY tree10NNNNNNNY = true := by decide +kernel
private theorem paint10NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNNNY act10NNNNNNNY cover pass10NNNNNNNY

private def act10NNNNNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2177, 2178, 2180, 2182, 4108]
private def act10NNNNNNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 6, 10, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 13, 74, 88, 134, 148, 262, 266, 522, 536, 641, 642, 656, 769, 770, 776, 778, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2054, 2058, 2113, 2114, 2120, 2177, 2178, 2180, 2182]
private def tree10NNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 1280, 2056], [4544, 10, 33, 1028, 522, 1044, 2058], [7680, 24, 130, 257, 88, 134], [2352, 129, 1026, 4104, 641, 1030, 1090], [20, 258, 2049, 4128, 148, 266, 770, 778, 1282, 2113], [520, 1088, 2176, 536, 776, 2177, 2178, 2180, 2182], [72, 260, 640, 642, 656, 1284, 2120], [1192, 6, 80, 513, 262, 2054], [66, 144, 4100, 74, 769, 1281, 2114], [34, 65, 264, 528, 2052, 1089], [768, 1040, 2050, 13, 1104], [132, 514, 1025, 2112], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNNNNY : fastAccepted act10NNNNNNNNY tree10NNNNNNNNY = true := by decide +kernel
private theorem paint10NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNNNNY act10NNNNNNNNY cover pass10NNNNNNNNY

private def act10NNNNNNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2177, 2178, 2180, 2182, 4108]
private def act10NNNNNNNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 260, 513, 528, 640, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 28, 73, 88, 133, 134, 148, 261, 641, 656, 778, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1284, 1285, 2053, 2054, 2057, 2060, 2113, 2114, 2120, 2121, 2177, 2178, 2180, 2182, 4108]
private def tree10NNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 1280, 2176], [7680, 20, 33, 66, 28, 148], [4544, 34, 1040, 2053, 2057, 2060], [2352, 12, 129, 1088, 641, 1090, 4108], [144, 1025, 4128, 778, 1029, 1089], [5, 24, 2050, 133, 261, 1285, 2114], [9, 640, 1028, 73, 1030, 1044, 1284, 2121], [80, 4104, 1104, 2177, 2178, 2180, 2182], [1192, 65, 528, 2052, 2054], [130, 260, 2049, 2113], [6, 257, 2056, 134, 1281, 2120], [72, 132, 513, 1026, 88], [2112, 4100, 656]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNNNNNY : fastAccepted act10NNNNNNNNNY tree10NNNNNNNNNY = true := by decide +kernel
private theorem paint10NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNNNNNY act10NNNNNNNNNY cover pass10NNNNNNNNNY

private def act10NNNNNNNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2177, 2178, 2180, 2182, 4108]
private def act10NNNNNNNNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2056, 2112, 4100, 4104, 4128, 28, 73, 74, 88, 261, 265, 266, 268, 521, 522, 536, 641, 656, 769, 770, 776, 1029, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 2057, 2113, 2120, 2121, 2182, 4108]
private def tree10NNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 1192, 260, 2112], [4544, 520, 1028, 521, 522, 536], [7680, 12, 33, 66, 28, 268], [2352, 513, 1026, 4104, 641, 1090, 4108], [80, 4128, 265, 769, 776, 1104, 2182], [65, 144, 514, 4100, 73, 770, 1089, 2113, 2121], [72, 640, 74, 88, 261, 1029, 1281, 1284, 1285, 2120], [612, 24, 258, 1025], [9, 528, 1280, 656, 1282, 2057], [5, 264, 1040, 266], [20, 34, 257, 2056, 1044], [10, 768, 1088, 2049], [129]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNNNNNNY : fastAccepted act10NNNNNNNNNNY tree10NNNNNNNNNNY = true := by decide +kernel
private theorem paint10NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNNNNNNY act10NNNNNNNNNNY cover pass10NNNNNNNNNNY

private def act10NNNNNNNNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 1285, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2177, 2178, 2180, 4108]
private def act10NNNNNNNNNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 258, 264, 513, 514, 520, 528, 640, 768, 1026, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 14, 28, 73, 74, 88, 134, 148, 266, 521, 522, 536, 641, 642, 656, 770, 776, 1090, 1104, 1285, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2177, 2178, 2180, 4108]
private def tree10NNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 1192, 768, 2052], [7680, 10, 129, 14, 74, 266], [4544, 12, 34, 513, 28, 2060], [2352, 66, 640, 4104, 641, 1090, 4108], [24, 2050, 4128, 536, 1285, 2114, 2178], [65, 132, 258, 73, 148, 770, 2113, 2121], [80, 520, 2176, 521, 522, 776, 1104, 2180], [612, 1040, 2056, 2057, 2058], [6, 9, 528, 1088, 656, 2054], [20, 264, 514, 2049, 2177], [33, 72, 130, 88, 134, 642, 2120], [144, 1026, 2112, 4100], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNNNNNNNY : fastAccepted act10NNNNNNNNNNNY tree10NNNNNNNNNNNY = true := by decide +kernel
private theorem paint10NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNNNNNNNY act10NNNNNNNNNNNY cover pass10NNNNNNNNNNNY

private def act10NNNNNNNNNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2121, 2177, 2178, 2180, 4108]
private def act10NNNNNNNNNNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 10, 12, 20, 24, 33, 34, 66, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2050, 2052, 2176, 4100, 4104, 4128, 14, 28, 133, 134, 148, 261, 262, 266, 268, 522, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1090, 1104, 1281, 1282, 1284, 2054, 2121, 2178, 2180, 4108]
private def tree10NNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 1192, 260], [4544, 20, 33, 514, 28, 1044], [7680, 144, 261, 262, 268], [2352, 6, 513, 14, 134, 1030], [640, 1028, 4128, 642, 656, 1284, 2121], [612, 24, 130, 257, 1281, 2178], [768, 1040, 2052, 769, 776, 1104, 2054, 2180], [5, 10, 80, 133, 266, 522, 1029], [12, 129, 1026, 641, 1090, 1282, 4108], [132, 258, 1088, 4104, 148, 770], [66, 264, 528, 1025, 2176, 4100], [34, 520, 1280, 536], [2050]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNNNNNNNNY : fastAccepted act10NNNNNNNNNNNNY tree10NNNNNNNNNNNNY = true := by decide +kernel
private theorem paint10NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNNNNNNNNY act10NNNNNNNNNNNNY cover pass10NNNNNNNNNNNNY

private def act10NNNNNNNNNNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 14, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4108]
private def act10NNNNNNNNNNNNNY : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 9, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 14, 73, 88, 133, 148, 261, 265, 521, 536, 641, 642, 656, 769, 770, 776, 1029, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2057, 2113, 2114, 2120, 2177, 2178, 2180]
private def tree10NNNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 612, 264, 2176], [4544, 514, 1040, 2056, 1044, 2057], [7680, 33, 80, 14], [2352, 130, 1025, 4104, 642, 1029, 1089], [24, 257, 2050, 4128, 261, 769, 1281, 2114, 2178], [1192, 20, 258, 2049, 770, 2113], [5, 520, 1088, 133, 776, 1090, 1104, 2053], [72, 640, 1280, 73, 88, 1282, 1284, 2120], [260, 513, 1026, 2112, 521, 641], [66, 129, 528, 1028, 536, 2177], [9, 34, 132, 768, 148, 2180], [65, 144, 2052, 656], [4100, 265]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNNNNNNNNNY : fastAccepted act10NNNNNNNNNNNNNY tree10NNNNNNNNNNNNNY = true := by decide +kernel
private theorem paint10NNNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNNNNNNNNNY act10NNNNNNNNNNNNNY cover pass10NNNNNNNNNNNNNY

private def act10NNNNNNNNNNNNNN : List Nat := [4115, 612, 1192, 2352, 4544, 7680, 5, 6, 9, 10, 12, 20, 24, 33, 34, 65, 66, 72, 80, 129, 130, 132, 144, 257, 258, 260, 264, 513, 514, 520, 528, 640, 768, 1025, 1026, 1028, 1040, 1088, 1280, 2049, 2050, 2052, 2056, 2112, 2176, 4100, 4104, 4128, 28, 73, 74, 88, 133, 134, 148, 261, 262, 265, 266, 268, 521, 522, 536, 641, 642, 656, 769, 770, 776, 1029, 1030, 1044, 1089, 1090, 1104, 1281, 1282, 1284, 2053, 2054, 2057, 2058, 2060, 2113, 2114, 2120, 2177, 2178, 2180, 4108]
private def tree10NNNNNNNNNNNNNN : EFLTwoFivesTwoQuads.Tree := .split 261 (.leaf [[4115, 612, 264, 2176], [7680, 24, 130, 88, 261], [4544, 6, 9, 521, 1030, 2057], [2352, 65, 73, 134, 642, 1089], [528, 1025, 2050, 4128, 536, 2054, 2114, 2178], [1192, 80, 514, 2052, 770], [640, 1280, 2056, 4100, 641, 656, 2058, 2120], [10, 1088, 266, 522, 1104, 2177, 2180], [12, 66, 129, 768, 28, 1090, 2060, 4108], [144, 520, 1026, 2049, 148, 776, 2113], [20, 258, 513, 2112, 4104, 1282], [33, 72, 1028, 74, 1044], [34, 132, 1040]]) (.split 266 (.leaf [[4115, 612, 1280, 2176], [7680, 65, 132, 73, 134, 148], [4544, 9, 20, 2050, 521, 1044], [2352, 5, 72, 514, 133, 1029], [1040, 4128, 266, 1104, 2053, 2177, 2180], [1192, 6, 80, 768, 769, 2054], [33, 640, 1026, 2056, 656, 2060, 2120], [528, 1028, 2049, 1030, 1284, 2057, 2113], [12, 129, 2112, 28, 641, 2114, 4108], [24, 130, 257, 4100, 88, 642, 1281, 2178], [520, 1088, 2052, 536, 1089, 1090], [66, 144, 260, 1025, 4104], [34, 513]]) (.split 2054 (.split 73 (.leaf [[4115, 1192, 260, 2112], [7680, 12, 33, 130, 28, 268], [4544, 513, 1040, 2054], [2352, 514, 1028, 73, 642], [20, 768, 4128, 148, 769, 770, 776, 1044], [66, 144, 2056, 656, 1029, 1281, 1284], [612, 10, 1280, 2049, 2177], [257, 528, 1088, 2176, 4100, 1090, 4108], [34, 80, 129, 264, 133, 641, 1104], [132, 520, 1025, 522, 536], [5, 24, 640, 1026, 1282], [258, 4104], []]) (.leaf [[4115, 612, 264, 2176], [4544, 9, 20, 1026, 521, 2057], [7680, 5, 24, 258, 88, 133], [2352, 10, 1025, 522, 1029, 1089], [1192, 513, 2112, 4100, 769], [12, 1280, 2049, 28, 1282, 2113, 2177, 4108], [33, 66, 132, 520, 536, 776, 1090], [257, 528, 4128, 265, 656, 1281, 2054], [34, 80, 260, 640, 268, 641, 1104], [72, 144, 768, 74, 148, 2120], [65, 130, 1028, 4104, 642, 1044, 1284], [129, 514, 1040, 2056, 770], [1088]])) (.split 2057 (.leaf [[4115, 612, 264, 2176], [4544, 6, 1040, 2057], [7680, 12, 66, 129, 28, 268], [2352, 72, 130, 1025, 134, 642], [5, 528, 1026, 4128, 536, 656, 1090, 1282], [1192, 20, 768, 2112, 769, 770], [10, 132, 1280, 74, 133, 148, 522, 2180], [520, 1028, 2050, 776, 1029, 1044, 2114, 2178], [80, 513, 88, 262, 641, 1030, 1284], [144, 257, 514, 2052, 4104, 1281], [33, 258, 640, 1088, 4100, 1104, 4108], [24, 34, 65, 260, 1089], []]) (.split 28 (.leaf [[4115, 612, 264, 2176], [4544, 10, 528, 1025, 1029, 2058], [7680, 6, 72, 129, 262], [2352, 65, 130, 4104, 134, 642, 1089], [1192, 768, 2112, 4100, 769, 770], [1026, 2049, 4128, 28, 1282, 2113, 2177], [80, 257, 2050, 265, 1281, 2178], [66, 260, 640, 74, 641, 656, 1090, 2114], [5, 34, 520, 1088, 133, 776, 1104, 2053], [9, 144, 1028, 73, 521, 1030, 1284], [132, 258, 513, 1040, 2056, 2120], [33, 514, 1280, 2052, 522, 2180], []]) (.split 73 (.leaf [[4115, 612, 1280, 2056], [7680, 24, 132, 133, 134], [2352, 514, 1025, 522, 642, 1029], [4544, 10, 513, 1028, 1044, 2058], [1192, 80, 258, 2052, 770, 2053], [520, 1088, 2176, 4128, 776, 1104, 2177, 2178, 2180], [144, 1026, 4100, 73, 656, 1282], [129, 260, 2050, 268, 641, 1284, 2114], [12, 130, 257, 769, 1281, 2060, 4108], [6, 33, 528, 2112, 262, 536, 1030], [20, 66, 768, 2049, 4104, 148, 1090], [5, 34, 264, 640, 1040], []]) (.leaf [[4115, 612, 1280, 2056], [7680, 6, 33, 72, 88, 134, 262], [4544, 513, 1040, 2058, 2060], [2352, 514, 1025, 522, 642, 1029, 1089], [1192, 5, 80, 258, 770, 2053], [9, 20, 2050, 4128, 265, 521, 1044, 2114, 2178], [640, 1026, 2112, 641, 656, 1030, 1282, 2120], [12, 129, 1088, 268, 1090, 1104, 2177, 4108], [10, 132, 768, 74, 133, 148, 2180], [24, 66, 260, 2049, 536, 1284], [34, 144, 257, 2052, 4104, 769, 1281], [65, 130, 520, 1028, 776, 2113], [264, 528, 2176, 4100]]))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass10NNNNNNNNNNNNNN : fastAccepted act10NNNNNNNNNNNNNN tree10NNNNNNNNNNNNNN = true := by decide +kernel
private theorem paint10NNNNNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNNNNNN) : Colourable 13 13 F :=
  fastAccepted_sound lin tree10NNNNNNNNNNNNNN act10NNNNNNNNNNNNNN cover pass10NNNNNNNNNNNNNN

private theorem paint10NNNNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 14 cover
  · have h : act10NNNNNNNNNNNNN.filter (keepWith 13 14) = act10NNNNNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNNNNNY F lin
  · have h : act10NNNNNNNNNNNNN.filter (fun y => y != 14) = act10NNNNNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNNNNNN F lin

private theorem paint10NNNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 2121 cover
  · have h : act10NNNNNNNNNNNN.filter (keepWith 13 2121) = act10NNNNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNNNNY F lin
  · have h : act10NNNNNNNNNNNN.filter (fun y => y != 2121) = act10NNNNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNNNNN F lin

private theorem paint10NNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 1285 cover
  · have h : act10NNNNNNNNNNN.filter (keepWith 13 1285) = act10NNNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNNNY F lin
  · have h : act10NNNNNNNNNNN.filter (fun y => y != 1285) = act10NNNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNNNN F lin

private theorem paint10NNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 2182 cover
  · have h : act10NNNNNNNNNN.filter (keepWith 13 2182) = act10NNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNNY F lin
  · have h : act10NNNNNNNNNN.filter (fun y => y != 2182) = act10NNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNNN F lin

private theorem paint10NNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 778 cover
  · have h : act10NNNNNNNNN.filter (keepWith 13 778) = act10NNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNY F lin
  · have h : act10NNNNNNNNN.filter (fun y => y != 778) = act10NNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNNN F lin

private theorem paint10NNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 13 cover
  · have h : act10NNNNNNNN.filter (keepWith 13 13) = act10NNNNNNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNY F lin
  · have h : act10NNNNNNNN.filter (fun y => y != 13) = act10NNNNNNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNNNNNN F lin

private theorem paint10NNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 2181 cover
  · have h : act10NNNNNNN.filter (keepWith 13 2181) = act10NNNNNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNNNNY F lin
  · have h : act10NNNNNNN.filter (fun y => y != 2181) = act10NNNNNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNNNNN F lin

private theorem paint10NNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 2122 cover
  · have h : act10NNNNNN.filter (keepWith 13 2122) = act10NNNNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNNNY F lin
  · have h : act10NNNNNN.filter (fun y => y != 2122) = act10NNNNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNNNN F lin

private theorem paint10NNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 1286 cover
  · have h : act10NNNNN.filter (keepWith 13 1286) = act10NNNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNNY F lin
  · have h : act10NNNNN.filter (fun y => y != 1286) = act10NNNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNNN F lin

private theorem paint10NNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNNN) : Colourable 13 13 F := by
  apply colorSplit lin 777 cover
  · have h : act10NNNN.filter (keepWith 13 777) = act10NNNNY := by decide +kernel
    rw [h]
    exact paint10NNNNY F lin
  · have h : act10NNNN.filter (fun y => y != 777) = act10NNNNN := by decide +kernel
    rw [h]
    exact paint10NNNNN F lin

private theorem paint10NNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NNN) : Colourable 13 13 F := by
  apply colorSplit lin 2062 cover
  · have h : act10NNN.filter (keepWith 13 2062) = act10NNNY := by decide +kernel
    rw [h]
    exact paint10NNNY F lin
  · have h : act10NNN.filter (fun y => y != 2062) = act10NNNN := by decide +kernel
    rw [h]
    exact paint10NNNN F lin

private theorem paint10NN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10NN) : Colourable 13 13 F := by
  apply colorSplit lin 2061 cover
  · have h : act10NN.filter (keepWith 13 2061) = act10NNY := by decide +kernel
    rw [h]
    exact paint10NNY F lin
  · have h : act10NN.filter (fun y => y != 2061) = act10NNN := by decide +kernel
    rw [h]
    exact paint10NNN F lin

private theorem paint10N (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act10N) : Colourable 13 13 F := by
  apply colorSplit lin 270 cover
  · have h : act10N.filter (keepWith 13 270) = act10NY := by decide +kernel
    rw [h]
    exact paint10NY F lin
  · have h : act10N.filter (fun y => y != 270) = act10NN := by decide +kernel
    rw [h]
    exact paint10NN F lin

private theorem paint10 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active10) : Colourable 13 13 F := by
  apply colorSplit lin 269 cover
  · have h : active10.filter (keepWith 13 269) = act10Y := by decide +kernel
    rw [h]
    exact paint10Y F lin
  · have h : active10.filter (fun y => y != 269) = act10N := by decide +kernel
    rw [h]
    exact paint10N F lin

theorem rootColor10 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active10) : Colourable 13 13 F :=
  paint10 F lin cover

end EFLSixAnchors
