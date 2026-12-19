module
public import EFL13.OuterBoxes.S16B015
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0255 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 4), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0251,N0252,N0253,N0254,True.intro⟩

theorem N0256 : CoverNode space [66, 130, 80, 144, 96, 160] 3 [(18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0246,N0250,N0255,True.intro⟩

theorem N0257 : CoverNode space [18, 66, 130, 80, 144, 96, 160] 2 [(129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 2 [(129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0220,N0229,N0241,N0256,True.intro⟩

theorem N0258 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 0), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 25610053250108421439112423758590575374403364198238677402 (by decide +kernel)

theorem N0259 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 0), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127255253307888749935548364046101978225054009415211463 (by decide +kernel)

theorem N0260 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 0), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135301662346354647242415745333411102393568307115529146 (by decide +kernel)

theorem N0261 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 0), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 181143731058327837749101744656816875945564933078315505 (by decide +kernel)

theorem N0262 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 0), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0258,N0259,N0260,N0261,True.intro⟩

theorem N0263 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 1), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 169096579994190072992356839942636160520233957452944467 (by decide +kernel)

theorem N0264 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 1), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1668545566860024186021110488219970751627786618265508 (by decide +kernel)

theorem N0265 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 1), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071856397111629885063451947190654581857674514537258 (by decide +kernel)

theorem N0266 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 1), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 1), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0263,N0264,N0265,True.intro⟩

theorem N0267 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 281746306145930513063732144245733995947186342763438510 (by decide +kernel)

theorem N0268 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 791697999946126674379605188616407661730000462201760 (by decide +kernel)

theorem N0269 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 3), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1440595838442659225756999369878765539875928706414497 (by decide +kernel)

theorem N0270 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728173700619570678373205873015222685401158104135739 (by decide +kernel)

end EFLOuterBoxes.S16
