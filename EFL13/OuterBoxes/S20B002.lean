module
public import EFL13.OuterBoxes.S20B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0031 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 32271833821423045120575921441183185663662129287930837399 (by decide +kernel)

theorem N0032 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 34444867504216254971466175336446631927360676137134026155 (by decide +kernel)

theorem N0033 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0030,N0031,N0032,True.intro⟩

theorem N0034 : CoverNode space [12, 132, 72, 136, 144, 160] 1 [(130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 1 [(130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0026,N0029,N0033,True.intro⟩

theorem N0035 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 0), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4974736274942176879574834865019411828239881145432312296698 (by decide +kernel)

theorem N0036 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 0), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24747098762282835660753283080532642953665638790442541084 (by decide +kernel)

theorem N0037 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21506139278709114467522382681060607327630645992104009081 (by decide +kernel)

theorem N0038 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 0), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 0), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0035,N0036,N0037,True.intro⟩

theorem N0039 : CoverNode space [136, 144, 160] 2 [(72, 0), (132, 0), (12, 1), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21186283571974094924111245788059647787528333191378851769 (by decide +kernel)

theorem N0040 : CoverNode space [136, 144, 160] 2 [(72, 2), (132, 0), (12, 1), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 129932572723581352772370894766981316652595539883083996 (by decide +kernel)

theorem N0041 : CoverNode space [136, 144, 160] 3 [(72, 3), (132, 0), (12, 1), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 175923879064071966455605048331481782692036648048755800 (by decide +kernel)

theorem N0042 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 1), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 72 2 [(132, 0), (12, 1), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0039,N0040,N0041,True.intro⟩

theorem N0043 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 203676060244043327702322997145273099119998101213403553 (by decide +kernel)

theorem N0044 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 1), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 1), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0042,N0043,True.intro⟩

theorem N0045 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 44032731868453874943176228225283798477084891072514181919 (by decide +kernel)

theorem N0046 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 2), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 200474170617782957538026058853243532755834330971912414 (by decide +kernel)

end EFLOuterBoxes.S20
