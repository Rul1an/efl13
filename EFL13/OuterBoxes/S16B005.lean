module
public import EFL13.OuterBoxes.S16B004
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0079 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 281984200799344087390967246567508555336589529105755184 (by decide +kernel)

theorem N0080 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 216167837628238304999076562196557107456900080054355126 (by decide +kernel)

theorem N0081 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0078,N0079,N0080,True.intro⟩

theorem N0082 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 0), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0073,N0077,N0081,True.intro⟩

theorem N0083 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24746974238501947736076019308178693430514105554543069207 (by decide +kernel)

theorem N0084 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 201805331333352373212532975608773716936635232631059479 (by decide +kernel)

theorem N0085 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0083,N0084,True.intro⟩

theorem N0086 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 246719794136124152189083889215002383366260818349557792 (by decide +kernel)

theorem N0087 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1667812999341217156501726849295368721753293469416173 (by decide +kernel)

theorem N0088 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0086,N0087,True.intro⟩

theorem N0089 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 259197151398377628022323696857791399747153959595276910 (by decide +kernel)

theorem N0090 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1070391518386330344200114588916924445567074654132395 (by decide +kernel)

theorem N0091 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0089,N0090,True.intro⟩

theorem N0092 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 1), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0085,N0088,N0091,True.intro⟩

theorem N0093 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21211382131342354052644487332584696035160551908142178083 (by decide +kernel)

theorem N0094 : CoverNode space [80, 144, 96, 160] 2 [(130, 1), (66, 0), (18, 2), (129, 2), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 267640457671623798073180222931449202645050156351627776 (by decide +kernel)

end EFLOuterBoxes.S16
