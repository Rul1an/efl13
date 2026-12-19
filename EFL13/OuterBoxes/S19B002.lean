module
public import EFL13.OuterBoxes.S19B001
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0031 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22250693246128455989306840208187815407773994610682981783 (by decide +kernel)

theorem N0032 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 243259179411544274538515291501877852674527365649222947 (by decide +kernel)

theorem N0033 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0031,N0032,True.intro⟩

theorem N0034 : CoverNode space [36, 132, 72, 136, 48, 144] 1 [(12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 1 [(12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0030,N0033,True.intro⟩

theorem N0035 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4174037870964636917290090641390111259430035016246176596754 (by decide +kernel)

theorem N0036 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 34332073455530749443376695808906238156888679594689387571 (by decide +kernel)

theorem N0037 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0035,N0036,True.intro⟩

theorem N0038 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 1), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45020421423359916029825211971937530132990801713400448176 (by decide +kernel)

theorem N0039 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 1), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 130419820687363794689821308856805999073236002500441023 (by decide +kernel)

theorem N0040 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 1), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 1), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0038,N0039,True.intro⟩

theorem N0041 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47682819573306349469850492282762267120653833900165151655 (by decide +kernel)

theorem N0042 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 176040040182182524234867348485806505790263191215306902 (by decide +kernel)

theorem N0043 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0041,N0042,True.intro⟩

theorem N0044 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 2), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0037,N0040,N0043,True.intro⟩

theorem N0045 : CoverNode space [12, 36, 132, 72, 136, 48, 144] 1 [(130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 1 [(130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0027,N0034,N0044,True.intro⟩

theorem N0046 : CoverNode space [130, 12, 36, 132, 72, 136, 48, 144] 0 [(66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 0 [(66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0014,N0045,True.intro⟩

end EFLOuterBoxes.S19
