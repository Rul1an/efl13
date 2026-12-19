module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data29
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree29 : EFLTwoFivesTwoQuads.Tree := .split 263 (.leaf [[553, 1106, 2304, 4100], [7680, 48, 72, 263], [4376, 65, 130, 1056, 642, 1060, 2113], [12, 129, 528, 2050, 76, 1036, 2082, 4225], [480, 10, 516, 1025, 2058], [2196, 34, 768, 1032, 4160, 4161], [17, 68, 136, 2080, 138, 580, 1160, 4164], [1152, 2056, 4128, 1153, 2120, 4130, 4132], [36, 576, 1280, 2049, 4224, 4226], [514, 1028, 2112, 4097], [640, 4098], [], []]) (.split 4103 (.leaf [[553, 1106, 260, 4224], [480, 528, 2056, 4103], [4376, 68, 129, 2050, 580, 1153, 2082], [7680, 12, 17, 130, 76], [10, 65, 768, 1056, 138, 772, 2058], [2196, 72, 514, 1280, 4128, 1281], [36, 2112, 642, 770, 1060, 2113, 2120], [48, 576, 1032, 2304, 1036, 1160, 2305, 2306], [34, 640, 1028, 2049, 4160, 1284], [136, 258, 516, 1025, 2080], [257, 1152], [], []]) (.leaf [[553, 1106, 260, 4224], [480, 7680, 12, 17, 14], [4376, 6, 1152, 2112, 7, 38, 518], [2056, 4128, 259, 261, 262, 774, 1285, 2120], [5, 48, 136, 258, 69, 770, 1029, 2306, 4101, 4165], [2196, 34, 72, 768, 1025, 4130], [257, 576, 4098, 1281, 2305, 4102, 4134, 4226], [3, 640, 1032, 4100, 2051, 2307, 4132, 4164], [68, 1056, 2304, 76, 131, 580, 4099, 4225, 4227], [129, 516, 2050, 4160, 772, 1153, 2058, 2082], [130, 1028, 2049, 642, 1036, 1060, 1284, 2113], [10, 36, 528, 1280, 4097, 138, 4161], [65, 514, 2080, 1160]]))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass29 : fastAccepted active29 tree29 = true := by decide +kernel
private theorem paint29 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active29) : Colourable 13 13 F :=
  fastAccepted_sound lin tree29 active29 cover pass29

theorem rootColor29 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active29) : Colourable 13 13 F :=
  paint29 F lin cover

end EFLSixAnchors
