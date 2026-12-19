module
public import EFL13.OuterBoxes.S16B019
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0319 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5233719275410028714627104882583919828259232797672 (by decide +kernel)

theorem N0320 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0316,N0317,N0318,N0319,True.intro⟩

theorem N0321 : CoverNode space [66, 130, 80, 144, 96, 160] 3 [(18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 3), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0311,N0315,N0320,True.intro⟩

theorem N0322 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 0), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292565863666092164312849740032652546227036850190537802 (by decide +kernel)

theorem N0323 : CoverNode space [80, 144, 96, 160] 4 [(130, 1), (66, 0), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1731158956820621442776706972487520087832196028853056 (by decide +kernel)

theorem N0324 : CoverNode space [80, 144, 96, 160] 4 [(130, 2), (66, 0), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1731158955834212745824265272650242259720728029558642 (by decide +kernel)

theorem N0325 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 0), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 510586992580769986361257743459295814376429064263680 (by decide +kernel)

theorem N0326 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 0), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 0), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0322,N0323,N0324,N0325,True.intro⟩

theorem N0327 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 1), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1607368048933558989336135423291090403698410678771564 (by decide +kernel)

theorem N0328 : CoverNode space [80, 144, 96, 160] 4 [(130, 2), (66, 1), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243544118409853039295184892246196115016841552699 (by decide +kernel)

theorem N0329 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 1), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5276446421424438025290393784873530496290486855294 (by decide +kernel)

theorem N0330 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 1), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 1), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0327,N0328,N0329,True.intro⟩

theorem N0331 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1607368048857678297547463360669506429884280555654574 (by decide +kernel)

theorem N0332 : CoverNode space [80, 144, 96, 160] 4 [(130, 1), (66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243544122899634506757585159509921758150266804467 (by decide +kernel)

theorem N0333 : CoverNode space [80, 144, 96, 160] 4 [(130, 2), (66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10230541787134337263417472654372221548881871960834 (by decide +kernel)

theorem N0334 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 3), (18, 4), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5966209855216225311185083911905669525821913984694 (by decide +kernel)

end EFLOuterBoxes.S16
