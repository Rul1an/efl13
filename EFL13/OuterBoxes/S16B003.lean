module
public import EFL13.OuterBoxes.S16B002
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0047 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0044,N0045,N0046,True.intro⟩

theorem N0048 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4354938724995972431597103326947867807463087605327311522295 (by decide +kernel)

theorem N0049 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21211506659457505754336128456502803813075438365751724377 (by decide +kernel)

theorem N0050 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 44732798027925147271444602531052580880276458417399292720 (by decide +kernel)

theorem N0051 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0048,N0049,N0050,True.intro⟩

theorem N0052 : CoverNode space [66, 130, 80, 144, 96, 160] 1 [(18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0047,N0051,True.intro⟩

theorem N0053 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4472064977761962279287585125223878471900161781255915878494 (by decide +kernel)

theorem N0054 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26061881991151843375321818998289532841727938895375685125 (by decide +kernel)

theorem N0055 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0053,N0054,True.intro⟩

theorem N0056 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21166446764325016595788923538268881461214449280164702504 (by decide +kernel)

theorem N0057 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 168972797754830575396071918577496268410222919851973811 (by decide +kernel)

theorem N0058 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0056,N0057,True.intro⟩

theorem N0059 : CoverNode space [66, 130, 80, 144, 96, 160] 1 [(18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0055,N0058,True.intro⟩

theorem N0060 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6819539314255850875790088950606095801441326118882471947556 (by decide +kernel)

theorem N0061 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22947921722953122246560193748743573226864456569041309627 (by decide +kernel)

theorem N0062 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 2), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22590765913028410419248708066058913202035201498237797010 (by decide +kernel)

end EFLOuterBoxes.S16
