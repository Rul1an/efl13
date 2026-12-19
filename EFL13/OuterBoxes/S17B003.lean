module
public import EFL13.OuterBoxes.S17B002
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0047 : CoverNode space [136, 80, 96, 192] 1 [(130, 1), (66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7593220359208259851416568885932525391992604740153763944181 (by decide +kernel)

theorem N0048 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3579783085069141707317792970766482554942352149322362613401 (by decide +kernel)

theorem N0049 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0046,N0047,N0048,True.intro⟩

theorem N0050 : CoverNode space [80, 96, 192] 2 [(136, 0), (130, 0), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8207252101674040041516694489830675135612018564476483284934 (by decide +kernel)

theorem N0051 : CoverNode space [80, 96, 192] 2 [(136, 1), (130, 0), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21779849756538598266701298059237472377534673455418386231 (by decide +kernel)

theorem N0052 : CoverNode space [80, 96, 192] 2 [(136, 2), (130, 0), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 17949624964391630325393796248135059123793113828380625505 (by decide +kernel)

theorem N0053 : CoverNode space [80, 96, 192] 3 [(136, 3), (130, 0), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 44407031850511324066832964271817410434986335352604089195 (by decide +kernel)

theorem N0054 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 136 2 [(130, 0), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0050,N0051,N0052,N0053,True.intro⟩

theorem N0055 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 44143349656500869088941053919244494347888888220980202371 (by decide +kernel)

theorem N0056 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 44732798027925147226812000991742277161632442741578867101 (by decide +kernel)

theorem N0057 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0054,N0055,N0056,True.intro⟩

theorem N0058 : CoverNode space [66, 130, 136, 80, 96, 192] 1 [(18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 0), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0049,N0057,True.intro⟩

theorem N0059 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6893973307002250594818559251979941409585371394253418922071 (by decide +kernel)

theorem N0060 : CoverNode space [80, 96, 192] 2 [(136, 0), (130, 2), (66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36724270009606210337542941363822569758058600900796201686 (by decide +kernel)

theorem N0061 : CoverNode space [80, 96, 192] 2 [(136, 1), (130, 2), (66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 129659596447687087131236512041875601957288083607285459 (by decide +kernel)

theorem N0062 : CoverNode space [80, 96, 192] 3 [(136, 3), (130, 2), (66, 0), (18, 1), (129, 0), (65, 1), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 219383945036163445408049941382173870903720943560313004 (by decide +kernel)

end EFLOuterBoxes.S17
