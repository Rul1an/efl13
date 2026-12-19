module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data30
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree30 : EFLTwoFivesTwoQuads.Tree := .leaf [[533, 4544, 1056, 2050], [106, 7680, 144, 257], [1164, 2352, 65, 514], [3, 80, 544, 131, 259, 1027, 1283, 2051, 2179, 4099], [640, 1025, 2056, 4098, 1057, 1089, 1281, 4102, 4114], [9, 36, 130, 1088, 146, 265, 642, 2178, 4105], [24, 68, 129, 258, 161, 770, 1282, 2177, 4120], [6, 33, 768, 1040, 776, 1104, 2054, 4129], [18, 576, 1280, 2049, 4100, 2057, 4132], [160, 264, 1026, 2052, 4097, 672, 1042, 2116], [260, 520, 2112, 4128, 262, 2113], [2176, 4104], [4112]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass30 : fastAccepted active30 tree30 = true := by decide +kernel
private theorem paint30 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active30) : Colourable 13 13 F :=
  fastAccepted_sound lin tree30 active30 cover pass30

theorem rootColor30 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active30) : Colourable 13 13 F :=
  paint30 F lin cover

end EFLSixAnchors
