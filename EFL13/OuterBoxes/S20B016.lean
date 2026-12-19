module
public import EFL13.OuterBoxes.S20B015
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0255 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 1), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127245739626666169721303544850641960388523792542555305 (by decide +kernel)

theorem N0256 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 1), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1717119943120724357892394990810058334448474393967478 (by decide +kernel)

theorem N0257 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 1), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1680444838352323951065084977521029488413576240457517 (by decide +kernel)

theorem N0258 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 1), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 1), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0255,N0256,N0257,True.intro⟩

theorem N0259 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 2), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 259491725437982610903064056069980303730808031212726864 (by decide +kernel)

theorem N0260 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 2), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1205972624434675527878832493839740808051327843160066 (by decide +kernel)

theorem N0261 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 2), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728850203963638645366955452498269588416333530688528 (by decide +kernel)

theorem N0262 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 2), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 2), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0259,N0260,N0261,True.intro⟩

theorem N0263 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 237036494269144795595021803746435284347964951338936372 (by decide +kernel)

theorem N0264 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1180711458836198129238374437051681027959956118015494 (by decide +kernel)

theorem N0265 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1186233362227870595188203964606852164150172212735530 (by decide +kernel)

theorem N0266 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728850203959674870036143621726786265182755468355290 (by decide +kernel)

theorem N0267 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0263,N0264,N0265,N0266,True.intro⟩

theorem N0268 : CoverNode space [72, 136, 144, 160] 4 [(132, 0), (12, 4), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292185939529570136089676914154710763234155792815797910 (by decide +kernel)

theorem N0269 : CoverNode space [72, 136, 144, 160] 4 [(132, 1), (12, 4), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1680444839539872068166325128811896358817944619785428 (by decide +kernel)

theorem N0270 : CoverNode space [72, 136, 144, 160] 4 [(132, 2), (12, 4), (130, 3), (66, 2), (18, 0), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728850204483721329079218312373452719509061362297133 (by decide +kernel)

end EFLOuterBoxes.S20
