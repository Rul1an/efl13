module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data18
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree18 : EFLTwoFivesTwoQuads.Tree := .leaf [[23, 616, 1280, 2176], [1164, 65, 768, 4112, 770, 2113], [68, 129, 258, 4104, 161, 641, 1282, 2177, 4120], [7680, 9, 80, 130, 162, 265], [640, 1025, 2056, 4100, 642, 656, 1057, 1089, 1281], [4544, 514, 1056, 2049, 2057], [2352, 66, 516, 4097, 1090, 4105], [160, 257, 1040, 2052, 4098, 769, 1104, 4106], [24, 33, 260, 2050, 772, 2114, 2178, 4129], [34, 144, 264, 513, 2112, 1058, 2116, 4130], [10, 36, 528, 1088, 266, 2058, 4132], [1026, 4128], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass18 : fastAccepted active18 tree18 = true := by decide +kernel
private theorem paint18 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active18) : Colourable 13 13 F :=
  fastAccepted_sound lin tree18 active18 cover pass18

theorem rootColor18 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active18) : Colourable 13 13 F :=
  paint18 F lin cover

end EFLSixAnchors
