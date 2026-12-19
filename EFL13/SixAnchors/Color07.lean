module
public import EFL13.SixAnchors.ColorKernel
public import EFL13.SixAnchors.Data07
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree07 : EFLTwoFivesTwoQuads.Tree := .leaf [[554, 1108, 257, 4224, 2305], [2182, 513, 1056, 529, 577, 769], [480, 9, 18, 13, 1033, 2057], [5, 144, 2056, 4160, 37, 261, 517, 773, 4162], [7680, 3, 12, 19, 67, 259], [36, 66, 129, 2304, 137, 145, 641, 657, 1153, 1161, 4225], [17, 72, 640, 1280, 4128, 1282, 2065, 4132], [528, 1025, 2112, 4100, 656, 1027, 1057, 1281, 1283, 2120], [768, 1032, 2064, 4097, 1160, 2096, 4099, 4101, 4161, 4163], [4376, 516, 1026, 2049, 2081, 2113], [33, 136, 258, 576, 49, 2097, 4129, 4133], [48, 65, 260, 1152, 4098, 73, 772, 2121], [2080]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass07 : accepted active07 tree07 = true := by decide +kernel
private theorem paint07 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active07) : Colourable 13 13 F :=
  accepted_sound lin tree07 active07 cover pass07

theorem rootColor07 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active07) : Colourable 13 13 F :=
  paint07 F lin cover

end EFLSixAnchors
