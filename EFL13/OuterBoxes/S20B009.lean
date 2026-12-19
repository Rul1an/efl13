module
public import EFL13.OuterBoxes.S20B008
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0143 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 0), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5802169434123656956063377077364939479621099756140849447136 (by decide +kernel)

theorem N0144 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36194301836916970799240904759805098215090971388986142424 (by decide +kernel)

theorem N0145 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 0), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 0), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0143,N0144,True.intro⟩

theorem N0146 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 1), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 41986819030591692731173365820521858983451461066107490666 (by decide +kernel)

theorem N0147 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 146031739045017134139056021628090920360620422650421104 (by decide +kernel)

theorem N0148 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 1), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 1), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0146,N0147,True.intro⟩

theorem N0149 : CoverNode space [136, 144, 160] 2 [(72, 0), (132, 0), (12, 2), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 32520477266763613641167754054673455206176945939581032998 (by decide +kernel)

theorem N0150 : CoverNode space [136, 144, 160] 2 [(72, 1), (132, 0), (12, 2), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 223797755697430276724877775618468064368179417120003472 (by decide +kernel)

theorem N0151 : CoverNode space [136, 144, 160] 3 [(72, 3), (132, 0), (12, 2), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 195092425137996460208962634336456206917389886002089988 (by decide +kernel)

theorem N0152 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 72 2 [(132, 0), (12, 2), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0149,N0150,N0151,True.intro⟩

theorem N0153 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 200457496649462451514447120423449192172167605920813736 (by decide +kernel)

theorem N0154 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0152,N0153,True.intro⟩

theorem N0155 : CoverNode space [12, 132, 72, 136, 144, 160] 1 [(130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 1 [(130, 1), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0145,N0148,N0154,True.intro⟩

theorem N0156 : CoverNode space [136, 144, 160] 2 [(72, 0), (132, 0), (12, 0), (130, 2), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5518432669131972375321035313551331149193246880992166369990 (by decide +kernel)

theorem N0157 : CoverNode space [136, 144, 160] 2 [(72, 1), (132, 0), (12, 0), (130, 2), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21720678665958954845085079352264795514447163412244126270 (by decide +kernel)

theorem N0158 : CoverNode space [136, 144, 160] 2 [(72, 2), (132, 0), (12, 0), (130, 2), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 33709992170244795572949290927504151534900428669032741395 (by decide +kernel)

end EFLOuterBoxes.S20
