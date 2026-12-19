module
public import EFL13.OuterBoxes.S17B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0031 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127131471096145453222607606255436836595445966026252425 (by decide +kernel)

theorem N0032 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0030,N0031,True.intro⟩

theorem N0033 : CoverNode space [66, 130, 136, 80, 96, 192] 1 [(18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0029,N0032,True.intro⟩

theorem N0034 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4521317540229258632110986827448690452676069457989758677318 (by decide +kernel)

theorem N0035 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 33812211707275761775182850734569193101031071548059802579 (by decide +kernel)

theorem N0036 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0034,N0035,True.intro⟩

theorem N0037 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 1), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 43889382007415083418716309030871179915117124411095311941 (by decide +kernel)

theorem N0038 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 1), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135796834645622268440779380223946360471090063883986938 (by decide +kernel)

theorem N0039 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 1), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0037,N0038,True.intro⟩

theorem N0040 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 48873556258086666613607616280651621974747830347366311074 (by decide +kernel)

theorem N0041 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 180896166649935679045786219890636526854210527273910772 (by decide +kernel)

theorem N0042 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0040,N0041,True.intro⟩

theorem N0043 : CoverNode space [66, 130, 136, 80, 96, 192] 2 [(18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0036,N0039,N0042,True.intro⟩

theorem N0044 : CoverNode space [18, 66, 130, 136, 80, 96, 192] 1 [(129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 1 [(129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0026,N0033,N0043,True.intro⟩

theorem N0045 : CoverNode space [129, 18, 66, 130, 136, 80, 96, 192] 0 [(65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 129 0 [(65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0014,N0044,True.intro⟩

theorem N0046 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 841128509640218601214253771257925792000248889409316234867429 (by decide +kernel)

end EFLOuterBoxes.S17
