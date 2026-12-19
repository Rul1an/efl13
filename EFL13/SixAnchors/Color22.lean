module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data22
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree22 : EFLTwoFivesTwoQuads.Tree := .leaf [[537, 4544, 2052, 2054], [1164, 2352, 576, 4097, 4099], [7680, 3, 20, 40, 84, 131, 259], [6, 72, 160, 7, 22, 262, 263, 518, 774, 2055, 4102, 4103, 4118], [516, 1040, 4104, 548, 580, 772, 2051, 2177, 2178, 2179], [1122, 264, 2176, 4100, 4101, 4116], [68, 257, 544, 4098, 672, 1281, 2116, 4106, 4114], [5, 18, 37, 69, 146, 261, 2053, 2117, 4133], [10, 33, 80, 260, 161, 2058, 4129], [36, 129, 514, 2056, 770, 2120, 4132], [130, 1280, 2049, 4112, 642, 2113], [65, 144, 768, 2050, 4128, 4136], [258, 640, 1025, 2112, 266]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass22 : fastAccepted active22 tree22 = true := by decide +kernel
private theorem paint22 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active22) : Colourable 13 13 F :=
  fastAccepted_sound lin tree22 active22 cover pass22

theorem rootColor22 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active22) : Colourable 13 13 F :=
  paint22 F lin cover

end EFLSixAnchors
