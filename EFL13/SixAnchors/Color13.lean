module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data13
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree13 : EFLTwoFivesTwoQuads.Tree := .split 2181 (.leaf [[83, 780, 4128], [2352, 68, 130, 4097, 642, 1092, 4105], [4544, 9, 20, 514, 546, 1044], [96, 1026, 4104, 608, 1282, 2181, 4120], [576, 1040, 2056, 4129, 4130, 4132, 4134], [1192, 513, 2112, 4098, 4102], [7680, 24, 34, 257, 38], [10, 36, 528, 1025, 100, 656, 1281, 2058, 4106], [6, 33, 72, 640, 4112, 1030, 2120], [544, 1088, 2050, 4100, 545, 4116], [144, 258, 1028], [1280], []]) (.leaf [[83, 780, 2176, 4128], [2352, 68, 514, 4097, 642, 1092, 4105], [4544, 9, 20, 34, 546, 1044, 2057], [33, 72, 1040, 134, 545, 2054, 2178, 2180, 2182, 4129], [640, 1088, 2056, 38, 656, 4102, 4130, 4132, 4133, 4134], [1192, 528, 2052, 4098, 2053, 2116], [7680, 6, 96, 144, 257], [24, 129, 1026, 641, 1030, 1282, 2177, 4120], [544, 1280, 4100, 2058, 2120, 4101, 4116], [5, 10, 2112, 37, 133, 1029, 4106], [132, 576, 1025, 2050, 4104, 148, 608, 1281], [36, 130, 513, 4112, 100], [258, 1028, 2049]])
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass13 : fastAccepted active13 tree13 = true := by decide +kernel
private theorem paint13 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active13) : Colourable 13 13 F :=
  fastAccepted_sound lin tree13 active13 cover pass13

theorem rootColor13 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active13) : Colourable 13 13 F :=
  paint13 F lin cover

end EFLSixAnchors
