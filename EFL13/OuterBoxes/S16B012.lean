module
public import EFL13.OuterBoxes.S16B011
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0191 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0188,N0189,N0190,True.intro⟩

theorem N0192 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 1), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 281984200799344087443365473072658879558415766902564759 (by decide +kernel)

theorem N0193 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 1), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071917512769530298119850017692667470794122829129722 (by decide +kernel)

theorem N0194 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 1), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 1), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0192,N0193,True.intro⟩

theorem N0195 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 244027947802889942678746716182739791691920416870392575 (by decide +kernel)

theorem N0196 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1407479421596247114602295225928234854681653957291021 (by decide +kernel)

theorem N0197 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728961561658174678163468418941842364654714611806491 (by decide +kernel)

theorem N0198 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 2), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0195,N0196,N0197,True.intro⟩

theorem N0199 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292061355293725344833687101601690772751589983558022912 (by decide +kernel)

theorem N0200 : CoverNode space [80, 144, 96, 160] 4 [(130, 1), (66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1071917513427092819790943212586664682157547355791506 (by decide +kernel)

theorem N0201 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1179407090911967109853278153509217575513382168398378 (by decide +kernel)

theorem N0202 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0199,N0200,N0201,True.intro⟩

theorem N0203 : CoverNode space [66, 130, 80, 144, 96, 160] 3 [(18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 3), (129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0191,N0194,N0198,N0202,True.intro⟩

theorem N0204 : CoverNode space [18, 66, 130, 80, 144, 96, 160] 2 [(129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 2 [(129, 2), (65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0165,N0175,N0187,N0203,True.intro⟩

theorem N0205 : CoverNode space [129, 18, 66, 130, 80, 144, 96, 160] 1 [(65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 129 1 [(65, 0), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0149,N0204,True.intro⟩

theorem N0206 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6756378101636242343955090944485194349380311249751259859831 (by decide +kernel)

end EFLOuterBoxes.S16
