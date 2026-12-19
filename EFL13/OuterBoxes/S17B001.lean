module
public import EFL13.OuterBoxes.S17B000
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0015 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 0), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 925347129112705905663567203387568643557263526255674293799744 (by decide +kernel)

theorem N0016 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 0), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6346648641160539915233023544380321140297735245264397084535 (by decide +kernel)

theorem N0017 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 0), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0015,N0016,True.intro⟩

theorem N0018 : CoverNode space [80, 96, 192] 1 [(136, 0), (130, 0), (66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 2982991368031255794463143051789230216753965288110498692835 (by decide +kernel)

theorem N0019 : CoverNode space [80, 96, 192] 2 [(136, 2), (130, 0), (66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36135015754261477618235474650756999974979999275778300259 (by decide +kernel)

theorem N0020 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 136 1 [(130, 0), (66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0018,N0019,True.intro⟩

theorem N0021 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24747098762282835660753283082027023702197680955835936154 (by decide +kernel)

theorem N0022 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 1), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0020,N0021,True.intro⟩

theorem N0023 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4454479239351288154042499082623904364616417355754521649897 (by decide +kernel)

theorem N0024 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 33577380355686581149696988956260000548447120901879551956 (by decide +kernel)

theorem N0025 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0023,N0024,True.intro⟩

theorem N0026 : CoverNode space [66, 130, 136, 80, 96, 192] 1 [(18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 0), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0017,N0022,N0025,True.intro⟩

theorem N0027 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 0), (18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7589684767070401359867514294743128953804895033345308032935 (by decide +kernel)

theorem N0028 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 0), (18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26776403112403035695520781253448115351031939782615527936 (by decide +kernel)

theorem N0029 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 0), (18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0027,N0028,True.intro⟩

theorem N0030 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 1), (129, 1), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21190585996024592233351780720689049604632854296518923247 (by decide +kernel)

end EFLOuterBoxes.S17
