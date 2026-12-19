module
public import EFL13.OuterBoxes.S20B004
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0079 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22632636540122329526813121300415383794121849510706253574 (by decide +kernel)

theorem N0080 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 200086123928065910591503066673989653938314200625530206 (by decide +kernel)

theorem N0081 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 288803245897445141050588202575173389759530004612886935 (by decide +kernel)

theorem N0082 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0079,N0080,N0081,True.intro⟩

theorem N0083 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 2), (66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0071,N0074,N0078,N0082,True.intro⟩

theorem N0084 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 1 [(66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0067,N0083,True.intro⟩

theorem N0085 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 0), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8057580852859854505148498435814184276066066191019286318898 (by decide +kernel)

theorem N0086 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 0), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21099950542260425659424010317479964128548169956581823387 (by decide +kernel)

theorem N0087 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22947921722953122246560193716696756828212268560296681219 (by decide +kernel)

theorem N0088 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47698809857349417266296808982317921079925028797928782574 (by decide +kernel)

theorem N0089 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 0), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 0), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0085,N0086,N0087,N0088,True.intro⟩

theorem N0090 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 1), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21185634364413503021779618040673771398000116722362893172 (by decide +kernel)

theorem N0091 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 243872828727261383184803542345562466182501211778604160 (by decide +kernel)

theorem N0092 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 200282981989274065770704914277850967319565849201734905 (by decide +kernel)

theorem N0093 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 1), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 1), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0090,N0091,N0092,True.intro⟩

theorem N0094 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45883282158006754016799575438917552069487269857732586447 (by decide +kernel)

end EFLOuterBoxes.S20
