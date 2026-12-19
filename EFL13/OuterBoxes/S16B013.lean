module
public import EFL13.OuterBoxes.S16B012
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0207 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40329773689491499445578687762616139171023219990154864225 (by decide +kernel)

theorem N0208 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22843317673400561553214962983242811167050513014903302257 (by decide +kernel)

theorem N0209 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47655327737617416726840628120949392789644512577402140005 (by decide +kernel)

theorem N0210 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0206,N0207,N0208,N0209,True.intro⟩

theorem N0211 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21187366695318643965774145303241678519502804902399270892 (by decide +kernel)

theorem N0212 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 247091166859481829706482049578656019564939377686611948 (by decide +kernel)

theorem N0213 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 259320929303473364552010542495460158541986119048441995 (by decide +kernel)

theorem N0214 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0211,N0212,N0213,True.intro⟩

theorem N0215 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47615125738662256690039923171310030814827182739733364165 (by decide +kernel)

theorem N0216 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 264691112591273060778757428023628821117392582796358255 (by decide +kernel)

theorem N0217 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 223107284369976421709843316278170139083383578623877612 (by decide +kernel)

theorem N0218 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 271140692036148774317563713178160879536823914000772337 (by decide +kernel)

theorem N0219 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0215,N0216,N0217,N0218,True.intro⟩

theorem N0220 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0210,N0214,N0219,True.intro⟩

theorem N0221 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40329773689491499439825177329577771574918521208544780642 (by decide +kernel)

theorem N0222 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 0), (18, 1), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 268011830394981475590578383134340862941631427329357468 (by decide +kernel)

end EFLOuterBoxes.S16
