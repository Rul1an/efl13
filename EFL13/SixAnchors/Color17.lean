module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data17
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree17 : EFLTwoFivesTwoQuads.Tree := .leaf [[1043, 4544, 36, 2056], [1164, 2352, 513, 4098], [7680, 5, 10, 144, 37, 69, 261], [66, 160, 516, 4104, 517, 532, 772, 773, 2114], [264, 640, 2052, 4128, 656, 2053, 2054, 2116, 2117, 2118], [616, 1280, 2050, 4100, 2178, 4101, 4116], [80, 257, 2176, 38, 265, 769, 4102, 4130, 4132, 4134], [6, 4097, 70, 262, 518, 774, 4105, 4129], [20, 129, 84, 161, 266, 641, 2058, 4106], [24, 33, 514, 2112, 642, 770, 4133], [65, 130, 260, 1056, 4112, 2113, 4120], [68, 258, 528, 2049, 2057, 2177], [9, 34, 768, 1088, 162]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass17 : fastAccepted active17 tree17 = true := by decide +kernel
private theorem paint17 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active17) : Colourable 13 13 F :=
  fastAccepted_sound lin tree17 active17 cover pass17

theorem rootColor17 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active17) : Colourable 13 13 F :=
  paint17 F lin cover

end EFLSixAnchors
