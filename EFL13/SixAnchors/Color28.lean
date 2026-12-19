module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data28
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree28 : EFLTwoFivesTwoQuads.Tree := .split 7 (.leaf [[585, 1170, 2340], [4152, 768, 1028, 2049, 770, 1092, 2177], [4544, 516, 1056, 2050, 532, 1057, 2058], [7680, 20, 33, 136, 258, 84], [640, 1280, 2112, 7, 672, 1288, 2128], [96, 272, 98, 140, 273, 784, 1120, 2184], [12, 66, 129, 528, 161, 1036, 2114], [17, 132, 264, 1088, 4098, 644, 2065], [34, 80, 1025, 2056, 4100, 546, 1281], [68, 160, 257, 514, 1032, 2064], [10, 544, 2176, 4097, 266], [], []]) (.leaf [[585, 1170, 2340], [4152, 6, 1280, 2176, 70, 518, 1281], [4544, 516, 1025, 2050, 532, 1057, 2058], [7680, 20, 160, 258, 21, 84, 266], [136, 272, 1056, 784, 1120, 2184, 4099, 4101, 4102, 4103], [33, 80, 1032, 4100, 35, 161, 1288, 2128], [12, 96, 768, 2049, 14, 140, 1036, 2065], [5, 66, 264, 528, 98, 133, 1029, 2114], [68, 129, 514, 546, 770, 1092, 2177], [3, 132, 1088, 259, 644, 2051], [17, 544, 1028, 2056, 4098, 273, 672], [34, 640, 2064, 4097], [10, 257, 2112]])
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass28 : fastAccepted active28 tree28 = true := by decide +kernel
private theorem paint28 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active28) : Colourable 13 13 F :=
  fastAccepted_sound lin tree28 active28 cover pass28

theorem rootColor28 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active28) : Colourable 13 13 F :=
  paint28 F lin cover

end EFLSixAnchors
