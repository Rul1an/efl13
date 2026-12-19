module
public import EFL13.OuterBoxes.S20B000
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0015 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 1), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6201080684162116809926463749909465089580892716135893940107 (by decide +kernel)

theorem N0016 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 25177574690327299042106219620570270701846640349567615737 (by decide +kernel)

theorem N0017 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 1), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 1), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0015,N0016,True.intro⟩

theorem N0018 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4526571969115584957438558872474429186575085592037020519607 (by decide +kernel)

theorem N0019 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 34126755613151584773871236298776896363206027836408861442 (by decide +kernel)

theorem N0020 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0018,N0019,True.intro⟩

theorem N0021 : CoverNode space [12, 132, 72, 136, 144, 160] 1 [(130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 1 [(130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0014,N0017,N0020,True.intro⟩

theorem N0022 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 0 [(66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 0 [(66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0008,N0021,True.intro⟩

theorem N0023 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 0), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 727505164091076696523403504113371773668436302704549106375409 (by decide +kernel)

theorem N0024 : CoverNode space [72, 136, 144, 160] 1 [(132, 1), (12, 0), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6467613773595195737004788954898377551384974208479815581658 (by decide +kernel)

theorem N0025 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3584744625448318472482805715468578965958194804517665963435 (by decide +kernel)

theorem N0026 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 0), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 0), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0023,N0024,N0025,True.intro⟩

theorem N0027 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 1), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4806836071255201856722517320792152808979482883693580063010 (by decide +kernel)

theorem N0028 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 30585441276161280312322859932012044036474807804597643533 (by decide +kernel)

theorem N0029 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 1), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 1), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0027,N0028,True.intro⟩

theorem N0030 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 1), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4852531629564936058855379064204509482739208549445396084370 (by decide +kernel)

end EFLOuterBoxes.S20
