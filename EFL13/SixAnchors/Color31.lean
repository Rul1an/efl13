module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data31
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree31 : EFLTwoFivesTwoQuads.Tree := .leaf [[533, 1128, 258, 2176], [142, 2352, 576, 1025], [3, 144, 520, 35, 67, 259, 1027, 1283, 2051, 2115, 4099, 4131], [7680, 9, 18, 36, 82, 265], [80, 768, 1152, 4128, 770, 776, 1153, 4132], [640, 1280, 2056, 4098, 1281, 1284, 4114, 4130], [65, 544, 1026, 4100, 672, 1042, 1282, 2113], [4544, 24, 33, 1028, 2050], [1040, 2112, 4097, 1168, 2114, 2116, 4105, 4129], [68, 129, 264, 514, 4112, 161, 2177], [34, 260, 2049, 546, 2057], [66, 160, 257, 2052, 4104, 578, 4120], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass31 : fastAccepted active31 tree31 = true := by decide +kernel
private theorem paint31 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active31) : Colourable 13 13 F :=
  fastAccepted_sound lin tree31 active31 cover pass31

theorem rootColor31 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active31) : Colourable 13 13 F :=
  paint31 F lin cover

end EFLSixAnchors
