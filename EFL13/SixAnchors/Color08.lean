module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data08
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree08 : EFLTwoFivesTwoQuads.Tree := .split 641 (.leaf [[4103, 600, 1280, 2176], [4544, 34, 1028, 2049, 546, 1044, 2057], [7680, 20, 66, 257, 98, 148, 265], [12, 1026, 4128, 641, 1042, 1090, 1282, 2060], [1192, 17, 68, 258, 770, 2116], [33, 260, 2050, 4112, 268, 772, 1284, 2114, 2178], [10, 36, 65, 144, 266, 548, 1089, 2058], [18, 96, 768, 2056, 97, 100, 146], [2352, 9, 130, 1088, 1092], [514, 1025, 2052, 4104, 1041, 1281, 2180], [264, 516, 1040, 2112, 2113], [132, 544], []]) (.split 770 (.leaf [[4103, 2352, 640, 1088], [4544, 544, 1040, 2052, 1041, 1042, 2060], [7680, 12, 18, 65, 97, 146, 268], [17, 68, 4104, 100, 145, 770, 1092, 2116], [34, 132, 264, 1025, 4112, 644, 1089, 2180], [96, 1028, 2049, 98, 1044, 1284, 2057, 2177], [1192, 20, 2112, 2113, 2114], [600, 36, 130, 257, 1281, 2178], [9, 516, 1026, 2176, 265, 548, 1090], [10, 129, 260, 4128, 2058], [66, 144, 513, 1280, 2056, 148, 545], [33, 2050], []]) (.leaf [[4103, 1192, 768, 2112], [4544, 10, 33, 1028, 545, 1044, 2058], [7680, 17, 36, 264, 100, 145, 266], [2352, 9, 640, 1088, 642, 644], [18, 68, 257, 4128, 146, 265, 769, 1092, 2116], [600, 129, 1280, 1282, 1284, 2177], [516, 1040, 2050, 4104, 548, 772, 1041, 2114, 2178], [66, 513, 2052, 4112, 98, 1090, 2060, 2180], [12, 65, 1026, 97, 268, 1042, 2113], [20, 130, 544, 1025, 2056, 1089, 1281], [96, 132, 258, 2049, 148, 2057], [34, 144, 260, 546], [514, 2176]]))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass08 : fastAccepted active08 tree08 = true := by decide +kernel
private theorem paint08 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active08) : Colourable 13 13 F :=
  fastAccepted_sound lin tree08 active08 cover pass08

theorem rootColor08 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active08) : Colourable 13 13 F :=
  paint08 F lin cover

end EFLSixAnchors
