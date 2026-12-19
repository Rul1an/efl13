module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data32
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def tree32 : EFLTwoFivesTwoQuads.Tree := .split 51 (.leaf [[480, 7680, 5, 10], [649, 1108, 2304, 4098], [2182, 4376, 576, 1056], [40, 144, 514, 4100, 578, 770, 1064, 2088, 4101], [72, 260, 1152, 51, 772, 2120], [516, 1026, 2049, 4224, 548, 1034, 2113, 2305], [66, 257, 528, 2080, 74, 261, 1281, 4162], [12, 65, 544, 1280, 2064, 1282, 4161], [258, 1032, 2112, 4128, 4132], [36, 768, 1025, 4160, 44], [2056, 4097], [], []]) (.split 1059 (.leaf [[2182, 4376, 576], [649, 1108, 258, 4128], [480, 7680, 12, 18], [36, 1152, 2049, 44, 548, 2065, 2113, 2305, 4132], [10, 48, 257, 4160, 261, 560, 2096], [516, 2112, 4224, 772, 1059, 2120], [514, 2056, 4097, 530, 770, 2088, 4101, 4161], [17, 66, 260, 1032, 2080, 578, 4162], [40, 65, 768, 2064, 4100], [5, 72, 144, 544, 1280, 4098], [528, 2304, 74], [], []]) (.leaf [[649, 1108, 2304, 4128, 4130], [2182, 4376, 544, 1025], [480, 7680, 10, 17], [33, 72, 514, 37, 530, 770, 1057, 2081, 4129, 4133], [34, 257, 4160, 42, 50, 261, 546, 562, 1281, 2305], [3, 12, 2064, 35, 67, 259, 1027, 1283, 4099, 4131, 4163], [65, 144, 516, 772, 1034, 1058, 1064, 1066, 2113, 4161], [48, 66, 260, 1152, 49, 74, 560, 2096, 2097, 4162], [36, 1026, 2049, 44, 548, 1282, 2065, 4132], [40, 576, 1280, 4097, 578, 2088, 4101], [18, 768, 1056, 2056, 4100, 19, 2120], [5, 258, 528, 1032, 2080, 4224], [2112, 4098]]))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass32 : fastAccepted active32 tree32 = true := by decide +kernel
private theorem paint32 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active32) : Colourable 13 13 F :=
  fastAccepted_sound lin tree32 active32 cover pass32

theorem rootColor32 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active32) : Colourable 13 13 F :=
  paint32 F lin cover

end EFLSixAnchors
