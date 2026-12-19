module
public import EFL13.OuterBoxes.S19B012
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0207 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 2), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0199,N0202,N0206,True.intro⟩

theorem N0208 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 0), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22951386408090672043990204616197672467277927334749445928 (by decide +kernel)

theorem N0209 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 0), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135807020166216994614557150558523575738484022932869321 (by decide +kernel)

theorem N0210 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 0), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 290680619241916700153162729563952626599856268261144334 (by decide +kernel)

theorem N0211 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 0), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 0), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0208,N0209,N0210,True.intro⟩

theorem N0212 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 1), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 145989137645390839121507396212523549559949958763360190 (by decide +kernel)

theorem N0213 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 1), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1700954575005161536364728933610707928515238605603212 (by decide +kernel)

theorem N0214 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 1), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 1), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0212,N0213,True.intro⟩

theorem N0215 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 2), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 271005679820924090335384650987463251091741560789468647 (by decide +kernel)

theorem N0216 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 2), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1603411226171291922410197355196314197224889759197870 (by decide +kernel)

theorem N0217 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 2), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1701015588773235980017108892126984521360009624189635 (by decide +kernel)

theorem N0218 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 2), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 2), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0215,N0216,N0217,True.intro⟩

theorem N0219 : CoverNode space [72, 136, 48, 144] 4 [(132, 0), (36, 4), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 289204650758638132697440489772716235691345493347992043 (by decide +kernel)

theorem N0220 : CoverNode space [72, 136, 48, 144] 4 [(132, 1), (36, 4), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1031519200404656421381411827865810824672571457606770 (by decide +kernel)

theorem N0221 : CoverNode space [72, 136, 48, 144] 5 [(132, 5), (36, 4), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 769337136618599586933427443724674514515429032199175 (by decide +kernel)

theorem N0222 : CoverNode space [132, 72, 136, 48, 144] 4 [(36, 4), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(36, 4), (12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0219,N0220,N0221,True.intro⟩

end EFLOuterBoxes.S19
