module
public import EFL13.OuterBoxes.S20B014
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0239 : CoverNode space [136, 144, 160] 2 [(72, 0), (132, 0), (12, 2), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 192427216850794092787004309087686974245847334775811293 (by decide +kernel)

theorem N0240 : CoverNode space [136, 144, 160] 2 [(72, 1), (132, 0), (12, 2), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 901355907219128751008660574272912380676600403508759 (by decide +kernel)

theorem N0241 : CoverNode space [136, 144, 160] 3 [(72, 3), (132, 0), (12, 2), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1133612791594081516014236901761045557883008421363978 (by decide +kernel)

theorem N0242 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 72 2 [(132, 0), (12, 2), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0239,N0240,N0241,True.intro⟩

theorem N0243 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1205972624434675526668418255393581435920569103030202 (by decide +kernel)

theorem N0244 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0242,N0243,True.intro⟩

theorem N0245 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127245739543480837992717954435206429317045781425819648 (by decide +kernel)

theorem N0246 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 995819793522706587072260616458755693267698284786777 (by decide +kernel)

theorem N0247 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1680444838188890144583785916779403306743093967240457 (by decide +kernel)

theorem N0248 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0245,N0246,N0247,True.intro⟩

theorem N0249 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 1), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0234,N0238,N0244,N0248,True.intro⟩

theorem N0250 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 0), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40352294878627098616775688917690194298622969504955017363 (by decide +kernel)

theorem N0251 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 0), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127255262004195943740885167502299154225459342586762969 (by decide +kernel)

theorem N0252 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 0), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 132461744365375822186130541759650232128489934465852170 (by decide +kernel)

theorem N0253 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 0), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292195461743278433221415465995223100537392698680637314 (by decide +kernel)

theorem N0254 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 0), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 0), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0250,N0251,N0252,N0253,True.intro⟩

end EFLOuterBoxes.S20
