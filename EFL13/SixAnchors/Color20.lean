module
public import EFL13.SixAnchors.ColorFast
public import EFL13.SixAnchors.Data20
@[expose] public section

namespace EFLSixAnchors
open EFLTree
open EFLTwoFivesTwoQuads (accepted accepted_sound)

private def act20Y : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 100, 148, 519, 552, 608, 648, 656, 2058, 2114, 2116, 2177, 2180, 2184, 4106, 4114, 4116, 4129, 4132, 4136]
private def tree20Y : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 4100], [2352, 136, 1088, 519], [1292, 640, 2112, 4097, 656, 2114, 4129], [18, 36, 257, 100, 648, 2184, 4132], [7680, 40, 66, 132, 148], [4544, 20, 33, 2050, 2058], [576, 1040, 2176, 4104, 2177, 2180, 4106, 4136], [544, 2049, 4112, 552, 608, 4114, 4116], [96, 129, 528, 2056, 4098], [68, 144, 258, 520, 1025, 4128, 2116], [10, 2052], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20Y : fastAccepted act20Y tree20Y = true := by decide +kernel
private theorem paint20Y (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20Y) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20Y act20Y cover pass20Y

private def act20N : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 22, 37, 70, 100, 133, 148, 259, 515, 517, 518, 522, 530, 532, 534, 545, 548, 549, 552, 578, 580, 582, 608, 612, 641, 644, 645, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2055, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4103, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 10, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 520, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 100, 133, 259, 534, 545, 552, 608, 641, 648, 769, 2051, 2053, 2058, 2114, 2116, 2177, 2180, 2181, 2184, 4099, 4101, 4106, 4129, 4132, 4133, 4136]
private def tree20NY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 2052], [4544, 33, 2056, 534], [2352, 129, 1088, 4104, 133, 641, 4106], [1292, 640, 2050, 4112, 2051, 2114], [5, 10, 576, 1040, 37, 2053, 2181, 4101, 4133], [7680, 96, 136, 257, 100, 259], [36, 513, 769, 2058, 2184, 4132], [520, 2112, 4097, 648, 2116, 4099, 4129], [132, 544, 4098, 545, 552, 608, 2180], [66, 2049, 4128, 2177, 4136], [40, 68, 258, 1025, 2176], [3, 144, 4100], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NY : fastAccepted act20NY tree20NY = true := by decide +kernel
private theorem paint20NY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NY act20NY cover pass20NY

private def act20NN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 22, 37, 70, 100, 133, 148, 259, 515, 517, 518, 522, 530, 532, 545, 548, 549, 552, 578, 580, 582, 608, 612, 641, 644, 645, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2055, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4103, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 6, 10, 18, 20, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 514, 520, 528, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 70, 148, 259, 522, 530, 549, 578, 648, 656, 770, 2051, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2184, 4099, 4102, 4106, 4114, 4116, 4118, 4136]
private def tree20NNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 4100], [4544, 10, 1040, 549, 2058], [2352, 576, 4098, 4099, 4102, 4106], [1292, 528, 2050, 4128, 656, 2051, 2114], [6, 129, 520, 22, 70, 2054, 2118, 4118], [7680, 3, 40, 132, 148, 259], [144, 514, 2112, 4097, 522, 770, 2116], [18, 1088, 2176, 530, 2177, 2180, 2184, 4114], [20, 66, 2049, 4104, 578, 4136], [96, 258, 640, 1025, 2056, 4112, 4116], [68, 136, 257, 648], [2052], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNY : fastAccepted act20NNY tree20NNY = true := by decide +kernel
private theorem paint20NNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNY act20NNY cover pass20NNY

private def act20NNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 22, 37, 70, 100, 133, 148, 259, 515, 517, 518, 522, 530, 532, 545, 548, 552, 578, 580, 582, 608, 612, 641, 644, 645, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2055, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4103, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 10, 18, 20, 33, 36, 40, 96, 129, 132, 136, 144, 257, 258, 513, 520, 528, 544, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 133, 148, 259, 545, 552, 582, 641, 648, 656, 769, 2051, 2053, 2058, 2177, 2180, 2181, 2184, 4099, 4101, 4106, 4114, 4116, 4129, 4132, 4133, 4136]
private def tree20NNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 2052], [2352, 129, 4104, 582], [4544, 20, 33, 520, 2050], [1292, 528, 2049, 4128, 2051, 2177], [18, 40, 1088, 133, 552, 2053, 2180, 2181, 4136], [7680, 3, 96, 132, 148, 259], [10, 36, 513, 1040, 641, 769, 2058, 4106], [640, 2112, 4097, 648, 656, 4099, 4101, 4129, 4133], [258, 544, 2176, 4112, 545, 2184, 4116], [5, 136, 4098, 37, 4114], [144, 257, 2056, 4100, 4132], [1025], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNY : fastAccepted act20NNNY tree20NNNY = true := by decide +kernel
private theorem paint20NNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNY act20NNNY cover pass20NNNY

private def act20NNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 22, 37, 70, 100, 133, 148, 259, 515, 517, 518, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 645, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2055, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4103, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 136, 144, 257, 258, 514, 520, 528, 544, 576, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 70, 100, 259, 522, 530, 552, 578, 608, 645, 770, 2051, 2054, 2058, 2114, 2116, 2118, 2184, 4099, 4102, 4106, 4114, 4116, 4118, 4129, 4132, 4136]
private def tree20NNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 2052], [2352, 10, 1088, 645, 4106], [4544, 36, 1040, 2050, 2051, 2058], [1292, 576, 2176, 4098, 608, 4099, 4114], [33, 66, 136, 4112, 70, 578, 2114, 2118], [7680, 3, 20, 40, 259], [514, 2049, 4100, 522, 770, 4116, 4132], [6, 520, 1025, 22, 552, 2054, 4102, 4118], [18, 68, 4128, 530, 2116, 4129, 4136], [96, 258, 528, 2056, 4097, 100, 2184], [144, 257, 544, 2112, 4104], [], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNY : fastAccepted act20NNNNY tree20NNNNY = true := by decide +kernel
private theorem paint20NNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNY act20NNNNY cover pass20NNNNY

private def act20NNNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 22, 37, 70, 100, 133, 148, 259, 515, 517, 518, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2055, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4103, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 100, 148, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 648, 656, 660, 769, 770, 2055, 2184, 4106, 4114, 4116, 4129, 4132, 4136]
private def tree20NNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 7680, 132, 258], [4544, 520, 1040, 552, 2055], [2352, 66, 640, 641, 644, 648], [1292, 544, 2176, 4098, 545, 608, 4114], [10, 257, 516, 532, 548, 580, 612, 660, 4106], [1186, 20, 513, 2056, 769, 4116], [96, 129, 514, 4100, 522, 530, 770], [40, 68, 528, 4097, 656], [33, 144, 576, 4104, 148, 578], [36, 136, 768, 1025, 4112, 100, 2184], [18, 2112, 4128, 4129, 4132, 4136], [1088], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNNY : fastAccepted act20NNNNNY tree20NNNNNY = true := by decide +kernel
private theorem paint20NNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNNY act20NNNNNY cover pass20NNNNNY

private def act20NNNNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 22, 37, 70, 100, 133, 148, 259, 515, 517, 518, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4103, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNNNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4104, 4112, 4128, 100, 148, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 648, 656, 660, 769, 770, 2058, 2114, 2116, 2177, 2180, 2184, 4103, 4136]
private def tree20NNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 7680, 36, 258], [2352, 520, 1088, 648, 4103], [4544, 18, 544, 545, 548, 552], [1292, 640, 2112, 4128, 641, 656, 2114], [10, 144, 576, 1025, 580, 608, 612, 2058], [1186, 513, 2052, 4112, 769, 2116], [33, 132, 514, 148, 522, 578, 770, 2180], [40, 66, 516, 2049, 532, 644, 660, 4136], [68, 129, 528, 2056, 100, 530], [20, 96, 768, 2176, 4104, 2177], [136, 257, 1040, 2184], [2050], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNNNY : fastAccepted act20NNNNNNY tree20NNNNNNY = true := by decide +kernel
private theorem paint20NNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNNNY act20NNNNNNY cover pass20NNNNNNY

private def act20NNNNNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 22, 37, 70, 100, 133, 148, 259, 515, 517, 518, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNNNNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 37, 100, 133, 148, 259, 518, 545, 552, 608, 641, 648, 656, 769, 2051, 2053, 2058, 2114, 2116, 2177, 2180, 2181, 2184, 4099, 4101, 4106, 4114, 4116, 4129, 4132, 4133, 4136]
private def tree20NNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 2052], [2352, 129, 1088, 4104, 518], [4544, 40, 1040, 2050, 552, 2051], [1292, 544, 2049, 4098, 608, 2177, 4114], [5, 10, 528, 37, 133, 2053, 2181, 4101, 4133], [7680, 3, 36, 144, 100, 259], [20, 66, 513, 2056, 148, 545, 769, 4116], [132, 520, 4097, 2180, 4099, 4129], [68, 640, 641, 656, 2116, 4106, 4136], [33, 136, 2112, 4112, 648, 2114], [18, 257, 576, 2176, 4128, 2184, 4132], [96, 1025, 4100, 2058], [258]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNNNNY : fastAccepted act20NNNNNNNY tree20NNNNNNNY = true := by decide +kernel
private theorem paint20NNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNNNNY act20NNNNNNNY cover pass20NNNNNNNY

private def act20NNNNNNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 22, 37, 70, 100, 133, 148, 259, 515, 517, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNNNNNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 7, 100, 148, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 648, 656, 660, 769, 770, 2058, 2114, 2116, 2177, 2180, 2184, 4106, 4114, 4116, 4129, 4132, 4136]
private def tree20NNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 7680, 36, 258], [1186, 513, 2052, 4104, 769, 2116], [2352, 520, 1088, 7, 648], [4544, 544, 1040, 2050, 545, 548, 552], [1292, 18, 129, 576, 608, 2177, 4114], [516, 1025, 2056, 4098, 532, 580, 612, 644, 660], [20, 33, 514, 148, 522, 578, 770, 4116], [40, 66, 640, 4100, 641, 656, 2114], [68, 136, 768, 2049, 4112, 100], [96, 528, 2176, 4097, 530, 2180, 2184], [144, 2112, 4128, 4129, 4132, 4136], [10, 132, 257, 2058, 4106], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNNNNNY : fastAccepted act20NNNNNNNNY tree20NNNNNNNNY = true := by decide +kernel
private theorem paint20NNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNNNNNY act20NNNNNNNNY cover pass20NNNNNNNNY

private def act20NNNNNNNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 37, 70, 100, 133, 148, 259, 515, 517, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNNNNNNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 514, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 70, 100, 148, 259, 517, 522, 530, 552, 578, 608, 648, 656, 770, 2051, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2184, 4099, 4102, 4106, 4114, 4116, 4118, 4129, 4132, 4136]
private def tree20NNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 2052], [7680, 3, 36, 144, 100, 259], [2352, 10, 1088, 517, 4106], [4544, 544, 1040, 2050, 2051, 2054, 2058], [1292, 66, 640, 4097, 656, 2114, 4129], [6, 33, 520, 22, 70, 648, 2118, 4102, 4118], [20, 514, 2049, 148, 522, 578, 770, 4116], [132, 576, 2056, 4098, 608, 4099, 4114], [40, 68, 129, 258, 4112, 552, 2116], [18, 1025, 2112, 4128, 530, 4132, 4136], [96, 528, 2176, 4104, 2177, 2180], [136, 257, 4100, 2184], []]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNNNNNNY : fastAccepted act20NNNNNNNNNY tree20NNNNNNNNNY = true := by decide +kernel
private theorem paint20NNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNNNNNNY act20NNNNNNNNNY cover pass20NNNNNNNNNY

private def act20NNNNNNNNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 37, 70, 100, 133, 148, 259, 515, 522, 530, 532, 545, 548, 552, 578, 580, 608, 612, 641, 644, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNNNNNNNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 40, 66, 129, 132, 136, 144, 257, 258, 513, 514, 520, 528, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 133, 148, 259, 515, 522, 530, 612, 641, 648, 656, 769, 770, 771, 2051, 2053, 2054, 2058, 2114, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4106, 4114, 4116, 4118, 4129, 4136]
private def tree20NNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 4100], [4544, 528, 2050, 2051, 2054, 2058], [10, 129, 1040, 612, 2177, 4106], [2352, 3, 132, 1088, 4104, 515], [1292, 66, 144, 4097, 656, 2114, 4129], [513, 2056, 4112, 641, 769, 771, 4116], [6, 520, 2049, 22, 648, 4102, 4118], [5, 514, 133, 522, 530, 770, 2053, 2181, 4101], [7680, 20, 33, 258, 148], [18, 640, 1025, 2052, 4128, 4136], [136, 4098, 2184, 4099, 4114], [40, 257, 2176, 259, 2180], [2112]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNNNNNNNY : fastAccepted act20NNNNNNNNNNY tree20NNNNNNNNNNY = true := by decide +kernel
private theorem paint20NNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNNNNNNNY act20NNNNNNNNNNY cover pass20NNNNNNNNNNY

private def act20NNNNNNNNNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 37, 70, 100, 133, 148, 259, 515, 522, 530, 532, 545, 548, 552, 578, 580, 608, 641, 644, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2181, 2184, 4099, 4101, 4102, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNNNNNNNNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2050, 2056, 2112, 4097, 4098, 4100, 4104, 4112, 4128, 22, 70, 100, 259, 515, 522, 530, 532, 545, 548, 552, 578, 580, 608, 648, 656, 769, 770, 771, 2058, 2114, 2181, 4099, 4102, 4106, 4114, 4116, 4118, 4129, 4132, 4136]
private def tree20NNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 4100], [2352, 136, 576, 4097, 580, 4099], [4544, 10, 516, 1025, 532, 548, 2058], [514, 4128, 522, 530, 578, 770, 2181], [1292, 33, 66, 528, 656, 2114, 4129], [68, 513, 2056, 4112, 515, 545, 769, 771], [257, 520, 1088, 648, 4102, 4116, 4118, 4132], [7680, 3, 36, 144, 100, 259], [18, 544, 22, 552, 608, 4114], [6, 40, 640, 1040, 70, 4136], [20, 96, 2050, 4104], [2112, 4098, 4106], [258]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNNNNNNNNY : fastAccepted act20NNNNNNNNNNNY tree20NNNNNNNNNNNY = true := by decide +kernel
private theorem paint20NNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNNNNNNNNY act20NNNNNNNNNNNY cover pass20NNNNNNNNNNNY

private def act20NNNNNNNNNNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 37, 70, 100, 133, 148, 259, 515, 522, 530, 532, 545, 548, 552, 578, 580, 608, 641, 644, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2184, 4099, 4101, 4102, 4106, 4114, 4116, 4118, 4129, 4132, 4133, 4136]
private def act20NNNNNNNNNNNNY : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 10, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4104, 4128, 37, 100, 133, 259, 515, 522, 545, 548, 552, 578, 580, 608, 641, 644, 648, 656, 769, 770, 771, 2051, 2053, 2058, 2114, 2116, 2177, 2180, 2184, 4118, 4129, 4136]
private def tree20NNNNNNNNNNNNY : EFLTwoFivesTwoQuads.Tree := .leaf [[89, 1186, 768, 2052], [2352, 10, 516, 4097, 580, 644], [513, 1088, 2056, 545, 641, 769, 4118], [4544, 36, 1040, 2050, 37, 548, 2058], [1292, 33, 640, 2112, 656, 2114, 4129], [144, 514, 4128, 515, 522, 578, 770, 771], [7680, 96, 129, 258, 100], [576, 4104, 133, 608, 2053, 2177, 2180], [3, 68, 520, 259, 552, 648, 2116], [5, 66, 136, 544, 2184], [40, 528, 1025, 2176, 4136], [132, 2049, 2051], [257]]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNNNNNNNNNY : fastAccepted act20NNNNNNNNNNNNY tree20NNNNNNNNNNNNY = true := by decide +kernel
private theorem paint20NNNNNNNNNNNNY (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNNNNNY) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNNNNNNNNNY act20NNNNNNNNNNNNY cover pass20NNNNNNNNNNNNY

private def act20NNNNNNNNNNNNN : List Nat := [89, 1186, 1292, 2352, 4544, 7680, 3, 5, 6, 10, 18, 20, 33, 36, 40, 66, 68, 96, 129, 132, 136, 144, 257, 258, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1040, 1088, 2049, 2050, 2052, 2056, 2112, 2176, 4097, 4098, 4100, 4104, 4112, 4128, 22, 37, 70, 100, 133, 148, 259, 515, 522, 530, 532, 545, 548, 552, 578, 580, 608, 641, 644, 648, 656, 660, 769, 770, 771, 2051, 2053, 2054, 2058, 2114, 2116, 2118, 2177, 2180, 2184, 4099, 4101, 4102, 4106, 4114, 4116, 4129, 4132, 4133, 4136]
private def tree20NNNNNNNNNNNNN : EFLTwoFivesTwoQuads.Tree := .split 660 (.leaf [[89, 1186, 768, 2052], [2352, 576, 4098, 4099, 4102, 4106], [10, 33, 1088, 660, 2058, 4129], [4544, 3, 36, 1040, 2056, 515], [1292, 18, 96, 2049, 608, 2177, 4114], [513, 2112, 4104, 545, 769, 771, 2116], [6, 520, 4097, 70, 552, 2054, 2118], [5, 514, 37, 522, 578, 770, 2053, 4101, 4133], [7680, 68, 129, 258, 100], [66, 544, 1025, 2176, 4100, 2184], [40, 2050, 2051, 2114, 4136], [136, 257, 4128, 259, 4132], [4112]]) (.split 2118 (.leaf [[89, 1186, 768, 4100], [4544, 10, 516, 2049, 532, 548], [520, 1040, 4097, 552, 648, 2118], [2352, 132, 1088, 4098, 644, 4099, 4106], [1292, 33, 528, 530, 656, 4129], [20, 513, 4104, 515, 545, 641, 769, 771], [514, 2176, 37, 522, 770, 4101, 4132, 4133], [7680, 3, 36, 144, 259], [129, 544, 4112, 608, 2177, 4114, 4116], [40, 258, 576, 133, 148, 4136], [5, 18, 96, 640, 2056], [136, 257, 4128, 2184], [1025]]) (.split 4133 (.leaf [[89, 1186, 768, 2052], [2352, 10, 516, 1025, 580, 644, 4106], [4544, 40, 528, 2049, 530, 532], [640, 2050, 656, 2058, 2114, 4133], [1292, 18, 129, 576, 608, 2177, 4114], [132, 514, 148, 515, 522, 578, 770, 771, 2180], [7680, 3, 20, 96, 136, 259], [144, 520, 1088, 552, 2051, 2054], [68, 513, 1040, 4098, 641, 769, 2116], [66, 257, 544, 2056, 4112, 70, 2184], [6, 2112, 22, 648], [258, 2176, 4104], []]) (.split 515 (.leaf [[89, 1186, 516], [1292, 144, 2112, 4128, 515], [2352, 6, 129, 520, 70, 4102], [4544, 5, 18, 544, 552, 2053], [7680, 36, 136, 258, 37, 100], [20, 96, 2049, 4104, 22, 148, 532], [40, 768, 1025, 2052, 4112, 2054, 2116, 2180], [2176, 4098, 548, 580, 608, 2177, 4106, 4114], [576, 2056, 4100, 2058, 2184, 4101, 4116, 4132], [66, 132, 1040, 133, 644, 2114, 4136], [10, 68, 528, 4097, 656, 4129], [33, 640, 1088, 2050, 648], [257]]) (.split 771 (.leaf [[89, 1186, 2052], [1292, 33, 144, 2112, 656, 2114, 4129], [2352, 10, 516, 4097, 580, 644], [4544, 1025, 2050, 532, 548, 2058], [132, 1088, 4128, 148, 771, 2180, 4136], [7680, 36, 66, 136, 37], [5, 576, 1040, 133, 608, 2053, 4101], [528, 2056, 4100, 2184, 4102, 4132], [6, 40, 129, 4112, 70, 552, 2054], [20, 96, 520, 2049, 22, 648, 4116], [68, 640, 4098, 100, 2116, 4106, 4114], [18, 544, 2176, 4104, 2177], []]) (.split 548 (.leaf [[89, 1186, 768, 2052], [4544, 10, 1025, 548, 2058], [1292, 66, 528, 2049, 4128, 656], [2352, 68, 640, 4098, 4099, 4106], [7680, 3, 20, 96, 136, 259], [5, 514, 133, 522, 530, 578, 770, 2053, 4101], [6, 40, 129, 22, 70, 641, 2054, 4102], [576, 2176, 4112, 2177, 2184, 4114, 4116], [18, 513, 4104, 769, 2116, 2180, 4136], [520, 1040, 2112, 4097, 648, 2114, 4129], [33, 144, 258, 1088, 2056, 4100], [132, 2050, 148, 2051], [257]]) (.split 2054 (.leaf [[89, 7680, 132, 258], [4544, 520, 1025, 552, 2054], [1292, 576, 2176, 4098, 608, 4099, 4114], [2352, 129, 1088, 4104, 133, 641, 4106], [1186, 513, 2112, 4112, 769, 4116], [3, 516, 4128, 259, 532, 580, 644, 4136], [5, 144, 514, 37, 522, 578, 770, 4101], [20, 33, 66, 2056, 148, 545, 4129], [10, 36, 768, 1040, 2049, 100, 2177, 4132], [18, 68, 640, 4097, 648], [40, 257, 528, 4100, 530, 656], [136, 544, 2184], [96]]) (.leaf [[89, 1186, 768, 2052], [4544, 20, 33, 2050, 532, 2058], [1292, 66, 528, 4128, 656, 2114, 4129], [2352, 10, 516, 1025, 580, 644, 4106], [7680, 3, 36, 144, 100, 259], [6, 40, 513, 22, 70, 641, 769, 4136], [5, 514, 37, 133, 522, 530, 578, 770, 2053, 4101], [18, 129, 520, 2112, 552, 2116, 4114], [576, 2176, 4100, 2177, 2184, 4102, 4116, 4132], [132, 258, 544, 4104, 148, 545, 608, 2180], [96, 640, 1040, 2056, 4097, 4099], [136, 1088, 2049, 4112, 648, 2051], [68, 257, 4098]])))))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem pass20NNNNNNNNNNNNN : fastAccepted act20NNNNNNNNNNNNN tree20NNNNNNNNNNNNN = true := by decide +kernel
private theorem paint20NNNNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNNNNNN) : Colourable 13 13 F :=
  fastAccepted_sound lin tree20NNNNNNNNNNNNN act20NNNNNNNNNNNNN cover pass20NNNNNNNNNNNNN

private theorem paint20NNNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 4118 cover
  · have h : act20NNNNNNNNNNNN.filter (keepWith 13 4118) = act20NNNNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNNNNNY F lin
  · have h : act20NNNNNNNNNNNN.filter (fun y => y != 4118) = act20NNNNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNNNNNN F lin

private theorem paint20NNNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 2181 cover
  · have h : act20NNNNNNNNNNN.filter (keepWith 13 2181) = act20NNNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNNNNY F lin
  · have h : act20NNNNNNNNNNN.filter (fun y => y != 2181) = act20NNNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNNNNN F lin

private theorem paint20NNNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 612 cover
  · have h : act20NNNNNNNNNN.filter (keepWith 13 612) = act20NNNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNNNY F lin
  · have h : act20NNNNNNNNNN.filter (fun y => y != 612) = act20NNNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNNNN F lin

private theorem paint20NNNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 517 cover
  · have h : act20NNNNNNNNN.filter (keepWith 13 517) = act20NNNNNNNNNY := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNNY F lin
  · have h : act20NNNNNNNNN.filter (fun y => y != 517) = act20NNNNNNNNNN := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNNN F lin

private theorem paint20NNNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 7 cover
  · have h : act20NNNNNNNN.filter (keepWith 13 7) = act20NNNNNNNNY := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNY F lin
  · have h : act20NNNNNNNN.filter (fun y => y != 7) = act20NNNNNNNNN := by decide +kernel
    rw [h]
    exact paint20NNNNNNNNN F lin

private theorem paint20NNNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 518 cover
  · have h : act20NNNNNNN.filter (keepWith 13 518) = act20NNNNNNNY := by decide +kernel
    rw [h]
    exact paint20NNNNNNNY F lin
  · have h : act20NNNNNNN.filter (fun y => y != 518) = act20NNNNNNNN := by decide +kernel
    rw [h]
    exact paint20NNNNNNNN F lin

private theorem paint20NNNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 4103 cover
  · have h : act20NNNNNN.filter (keepWith 13 4103) = act20NNNNNNY := by decide +kernel
    rw [h]
    exact paint20NNNNNNY F lin
  · have h : act20NNNNNN.filter (fun y => y != 4103) = act20NNNNNNN := by decide +kernel
    rw [h]
    exact paint20NNNNNNN F lin

private theorem paint20NNNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNNN) : Colourable 13 13 F := by
  apply colorSplit lin 2055 cover
  · have h : act20NNNNN.filter (keepWith 13 2055) = act20NNNNNY := by decide +kernel
    rw [h]
    exact paint20NNNNNY F lin
  · have h : act20NNNNN.filter (fun y => y != 2055) = act20NNNNNN := by decide +kernel
    rw [h]
    exact paint20NNNNNN F lin

private theorem paint20NNNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNNN) : Colourable 13 13 F := by
  apply colorSplit lin 645 cover
  · have h : act20NNNN.filter (keepWith 13 645) = act20NNNNY := by decide +kernel
    rw [h]
    exact paint20NNNNY F lin
  · have h : act20NNNN.filter (fun y => y != 645) = act20NNNNN := by decide +kernel
    rw [h]
    exact paint20NNNNN F lin

private theorem paint20NNN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NNN) : Colourable 13 13 F := by
  apply colorSplit lin 582 cover
  · have h : act20NNN.filter (keepWith 13 582) = act20NNNY := by decide +kernel
    rw [h]
    exact paint20NNNY F lin
  · have h : act20NNN.filter (fun y => y != 582) = act20NNNN := by decide +kernel
    rw [h]
    exact paint20NNNN F lin

private theorem paint20NN (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20NN) : Colourable 13 13 F := by
  apply colorSplit lin 549 cover
  · have h : act20NN.filter (keepWith 13 549) = act20NNY := by decide +kernel
    rw [h]
    exact paint20NNY F lin
  · have h : act20NN.filter (fun y => y != 549) = act20NNN := by decide +kernel
    rw [h]
    exact paint20NNN F lin

private theorem paint20N (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ act20N) : Colourable 13 13 F := by
  apply colorSplit lin 534 cover
  · have h : act20N.filter (keepWith 13 534) = act20NY := by decide +kernel
    rw [h]
    exact paint20NY F lin
  · have h : act20N.filter (fun y => y != 534) = act20NN := by decide +kernel
    rw [h]
    exact paint20NN F lin

private theorem paint20 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active20) : Colourable 13 13 F := by
  apply colorSplit lin 519 cover
  · have h : active20.filter (keepWith 13 519) = act20Y := by decide +kernel
    rw [h]
    exact paint20Y F lin
  · have h : active20.filter (fun y => y != 519) = act20N := by decide +kernel
    rw [h]
    exact paint20N F lin

theorem rootColor20 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active20) : Colourable 13 13 F :=
  paint20 F lin cover

end EFLSixAnchors
