module
public import EFL13.OuterBoxes.S19B018
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0303 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1701184624808001760787874198923022652791232970761932 (by decide +kernel)

theorem N0304 : CoverNode space [72, 136, 48, 144] 3 [(132, 2), (36, 3), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 935477814167537945960051574252086596722698949435775 (by decide +kernel)

theorem N0305 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1731103713711610822846277680495459568847584452725508 (by decide +kernel)

theorem N0306 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0302,N0303,N0304,N0305,True.intro⟩

theorem N0307 : CoverNode space [72, 136, 48, 144] 4 [(132, 0), (36, 4), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292194564640357193293448230331301186493418302168655207 (by decide +kernel)

theorem N0308 : CoverNode space [72, 136, 48, 144] 4 [(132, 1), (36, 4), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728961920948859087317899227453554609507485428138912 (by decide +kernel)

theorem N0309 : CoverNode space [72, 136, 48, 144] 4 [(132, 2), (36, 4), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728961920418230636211534426589321168239184206169302 (by decide +kernel)

theorem N0310 : CoverNode space [72, 136, 48, 144] 5 [(132, 5), (36, 4), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 637549469877915671108037252166587299192003681529343 (by decide +kernel)

theorem N0311 : CoverNode space [132, 72, 136, 48, 144] 4 [(36, 4), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(36, 4), (12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0307,N0308,N0309,N0310,True.intro⟩

theorem N0312 : CoverNode space [36, 132, 72, 136, 48, 144] 3 [(12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 3 [(12, 0), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0293,N0297,N0301,N0306,N0311,True.intro⟩

theorem N0313 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 0), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 238440800038057280951703644243634528940486790054994742 (by decide +kernel)

theorem N0314 : CoverNode space [72, 136, 48, 144] 3 [(132, 2), (36, 0), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1680252695431718538694281004396708373343778788302634 (by decide +kernel)

theorem N0315 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 0), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1679040537208645305606660095937852536312681874594286 (by decide +kernel)

theorem N0316 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 0), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 0), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0313,N0314,N0315,True.intro⟩

theorem N0317 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 2), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1717657084070842901240405572866414830861143855320206 (by decide +kernel)

theorem N0318 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 2), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6342740869417040660822637353067044181067955460933 (by decide +kernel)

end EFLOuterBoxes.S19
