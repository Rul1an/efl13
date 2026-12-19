module
public import EFL13.OuterBoxes.S16B009
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0159 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 244027947802889942662751125905942155828712248319805688 (by decide +kernel)

theorem N0160 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0157,N0158,N0159,True.intro⟩

theorem N0161 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22611684378989589910608128867888478699552556395703060870 (by decide +kernel)

theorem N0162 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 133796948988104082308872269716880178214254551726139143 (by decide +kernel)

theorem N0163 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292061355458503073801687256797919992502353814405922329 (by decide +kernel)

theorem N0164 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0161,N0162,N0163,True.intro⟩

theorem N0165 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 0), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0153,N0156,N0160,N0164,True.intro⟩

theorem N0166 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26187405239181805693506734818183054058013381041403956518 (by decide +kernel)

theorem N0167 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 198586767728288754444945740273753246822225298240798970 (by decide +kernel)

theorem N0168 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0166,N0167,True.intro⟩

theorem N0169 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 268011830394981475590578383133884742480201069776466562 (by decide +kernel)

theorem N0170 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1668545489920430542667069767088163774184240311134661 (by decide +kernel)

theorem N0171 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0169,N0170,True.intro⟩

theorem N0172 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 281984200799344087390967247184173007416749093855899933 (by decide +kernel)

theorem N0173 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071917512606702654303496894353638395716311899015079 (by decide +kernel)

theorem N0174 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 1), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0172,N0173,True.intro⟩

end EFLOuterBoxes.S16
