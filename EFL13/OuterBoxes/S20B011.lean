module
public import EFL13.OuterBoxes.S20B010
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0175 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 2), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 2), (66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0163,N0166,N0170,N0174,True.intro⟩

theorem N0176 : CoverNode space [130, 12, 132, 72, 136, 144, 160] 1 [(66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0142,N0155,N0175,True.intro⟩

theorem N0177 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 0), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7452902619349349550526954726923503822343315293903191122068 (by decide +kernel)

theorem N0178 : CoverNode space [72, 136, 144, 160] 1 [(132, 1), (12, 0), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 44478647227199759724132401202418487036142782493511569199 (by decide +kernel)

theorem N0179 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26054899165743447074022397015152734727528419672307811082 (by decide +kernel)

theorem N0180 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 0), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 0), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0177,N0178,N0179,True.intro⟩

theorem N0181 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 1), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21503880259963178624332394885098135333741976834282812619 (by decide +kernel)

theorem N0182 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 264969467595408892206611105803730395196721018444621134 (by decide +kernel)

theorem N0183 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 1), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 1), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0181,N0182,True.intro⟩

theorem N0184 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40060478670928432126865853916046652020870774950904700271 (by decide +kernel)

theorem N0185 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 158038616268531701034270550550161188458881318412353003 (by decide +kernel)

theorem N0186 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135825332430598123421731540899331304943596245357379725 (by decide +kernel)

theorem N0187 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0184,N0185,N0186,True.intro⟩

theorem N0188 : CoverNode space [12, 132, 72, 136, 144, 160] 1 [(130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 1 [(130, 0), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0180,N0183,N0187,True.intro⟩

theorem N0189 : CoverNode space [136, 144, 160] 2 [(72, 0), (132, 0), (12, 0), (130, 2), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22386652749685335690676435243343745343745895347548134970 (by decide +kernel)

theorem N0190 : CoverNode space [136, 144, 160] 2 [(72, 2), (132, 0), (12, 0), (130, 2), (66, 1), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 201267138642310333867513535659630073854728691531866321 (by decide +kernel)

end EFLOuterBoxes.S20
