module
public import EFL13.OuterBoxes.S16B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0031 : CoverNode space [66, 130, 80, 144, 96, 160] 1 [(18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0027,N0030,True.intro⟩

theorem N0032 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 0), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4429479046153512631764315814837756211741495336896117628980 (by decide +kernel)

theorem N0033 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 0), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 34399723355387531789126589112461125801735296606078610976 (by decide +kernel)

theorem N0034 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 0), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0032,N0033,True.intro⟩

theorem N0035 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 1), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22947921722953122246560193740139037760062137620983367865 (by decide +kernel)

theorem N0036 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 1), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135796834646278674419226806332869585315743690095404849 (by decide +kernel)

theorem N0037 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 1), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0035,N0036,True.intro⟩

theorem N0038 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47634409271656237221587458104111458062848334713960451369 (by decide +kernel)

theorem N0039 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 180896166605655546514055064435048220774736275680609321 (by decide +kernel)

theorem N0040 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0038,N0039,True.intro⟩

theorem N0041 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0034,N0037,N0040,True.intro⟩

theorem N0042 : CoverNode space [18, 66, 130, 80, 144, 96, 160] 1 [(129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 1 [(129, 1), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0024,N0031,N0041,True.intro⟩

theorem N0043 : CoverNode space [129, 18, 66, 130, 80, 144, 96, 160] 0 [(65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 129 0 [(65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0014,N0042,True.intro⟩

theorem N0044 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1165724965976767208770253382487319432496476786622855927839642 (by decide +kernel)

theorem N0045 : CoverNode space [80, 144, 96, 160] 1 [(130, 1), (66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4875824621189974620632019327478214839087246667906049399316 (by decide +kernel)

theorem N0046 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3580664973086522842142252099461058202462791032491333051759 (by decide +kernel)

end EFLOuterBoxes.S16
