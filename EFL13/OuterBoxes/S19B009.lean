module
public import EFL13.OuterBoxes.S19B008
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0143 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 1), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45022068794664617327663221575810720337715069508919507037 (by decide +kernel)

theorem N0144 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 1), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 1), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0142,N0143,True.intro⟩

theorem N0145 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6965251858851094235105282771034558842020200491097843087002 (by decide +kernel)

theorem N0146 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 2), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 41984105126215493492882558151878061679435809883265925692 (by decide +kernel)

theorem N0147 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45032466517006384637566131932447129817579297134091174862 (by decide +kernel)

theorem N0148 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0145,N0146,N0147,True.intro⟩

theorem N0149 : CoverNode space [36, 132, 72, 136, 48, 144] 1 [(12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 1 [(12, 0), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0141,N0144,N0148,True.intro⟩

theorem N0150 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 0), (12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7460381081460116921769867386013470914437187721706437334787 (by decide +kernel)

theorem N0151 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 0), (12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 25766973966686186533451862204365228058631948579719868440 (by decide +kernel)

theorem N0152 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 0), (12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 0), (12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0150,N0151,True.intro⟩

theorem N0153 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 38162597065495380679557978608434469175976742631273042015 (by decide +kernel)

theorem N0154 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 243268701789109068904196596901905380422515412460717757 (by decide +kernel)

theorem N0155 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0153,N0154,True.intro⟩

theorem N0156 : CoverNode space [36, 132, 72, 136, 48, 144] 1 [(12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 1 [(12, 1), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0152,N0155,True.intro⟩

theorem N0157 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6118817543538499905545095060219737400640046696711930058249 (by decide +kernel)

theorem N0158 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 0), (12, 2), (130, 0), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36207592159979859767772147376912326317808395893493413904 (by decide +kernel)

end EFLOuterBoxes.S19
