module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data14
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree14 : EFLTwoFivesTwoQuads.Tree := .leaf [[4115, 588, 1280, 2176], [2352, 129, 1026, 4104, 133, 641, 1090], [4544, 9, 20, 34, 546, 1044, 2057], [7680, 24, 66, 260, 98, 261], [96, 640, 2056, 656, 1281, 1282, 1284, 1285, 1286], [80, 768, 4128, 1104, 2053, 2177, 2180, 2181, 2182], [1192, 65, 514, 2052, 770], [36, 257, 1040, 2050, 265, 769, 2114, 2178, 4132], [6, 528, 1025, 38, 134, 262, 1089, 2054], [10, 132, 513, 1088, 148, 266, 545, 2058], [5, 130, 264, 2112, 37, 642, 1029], [144, 258, 544, 2049, 4100, 2113], [33, 1028, 97, 1030]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass14 : fastAccepted active14 tree14 = true := by decide +kernel
private theorem paint14 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active14) : Colourable 13 13 F :=
  fastAccepted_sound lin tree14 active14 cover pass14

theorem rootColor14 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active14) : Colourable 13 13 F :=
  paint14 F lin cover

end EFLSixAnchors
