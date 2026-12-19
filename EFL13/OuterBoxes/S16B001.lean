module
public import EFL13.OuterBoxes.S16B000
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0015 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 0), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 963764873012642357887683784457037133787170389039013779354686 (by decide +kernel)

theorem N0016 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 0), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6147483925523358173022742810492274766478023816011923780795 (by decide +kernel)

theorem N0017 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 0), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0015,N0016,True.intro⟩

theorem N0018 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4281573177106555777409012572875715306882824540017589396786 (by decide +kernel)

theorem N0019 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24747098762282835660753283052311088543520777566159348197 (by decide +kernel)

theorem N0020 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0018,N0019,True.intro⟩

theorem N0021 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4426843042784936685306689439651142720533966392155910540650 (by decide +kernel)

theorem N0022 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 34126021658769464566481766621578061084125134953559261668 (by decide +kernel)

theorem N0023 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0021,N0022,True.intro⟩

theorem N0024 : CoverNode space [66, 130, 80, 144, 96, 160] 1 [(18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 0), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0017,N0020,N0023,True.intro⟩

theorem N0025 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 0), (18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7459640312706762438618498664871142016901959844025683982410 (by decide +kernel)

theorem N0026 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 0), (18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24702038871484610279220455485236216723355868709320128572 (by decide +kernel)

theorem N0027 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 0), (18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0025,N0026,True.intro⟩

theorem N0028 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40204250441461537126953612675006336039355333562856767457 (by decide +kernel)

theorem N0029 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127131471068529252329591999682607165593833473122261427 (by decide +kernel)

theorem N0030 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0028,N0029,True.intro⟩

end EFLOuterBoxes.S16
