module
public import EFL13.OuterBoxes.S19B003
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0063 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 0), (12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 0), (12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0061,N0062,True.intro⟩

theorem N0064 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47909493186924530457219796206980166635302593019893361137 (by decide +kernel)

theorem N0065 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 133702700417138570775818662526679063920406004984682389 (by decide +kernel)

theorem N0066 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0064,N0065,True.intro⟩

theorem N0067 : CoverNode space [36, 132, 72, 136, 48, 144] 1 [(12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 1 [(12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0063,N0066,True.intro⟩

theorem N0068 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8111662376014014802947881514347096961896395520855455731455 (by decide +kernel)

theorem N0069 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 0), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45292390045653957461152452735518049881833272759769995300 (by decide +kernel)

theorem N0070 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 41971478485460589936499088997986649420343595873784937425 (by decide +kernel)

theorem N0071 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0068,N0069,N0070,True.intro⟩

theorem N0072 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 1), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 37949237204706464822187556770649141145601972806622630424 (by decide +kernel)

theorem N0073 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 1), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 132029102489895604079448715954316993353645524205478086 (by decide +kernel)

theorem N0074 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 1), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 1), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0072,N0073,True.intro⟩

theorem N0075 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22933674775512291942077823738901026893701820489511647673 (by decide +kernel)

theorem N0076 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 243069546728466549370442208468513656237014052004521578 (by decide +kernel)

theorem N0077 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 285738561708419251755722656498526419612940280298238915 (by decide +kernel)

theorem N0078 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0075,N0076,N0077,True.intro⟩

end EFLOuterBoxes.S19
