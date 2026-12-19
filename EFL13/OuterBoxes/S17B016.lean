module
public import EFL13.OuterBoxes.S17B015
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0255 : CoverNode space [80, 96, 192] 2 [(136, 2), (130, 1), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1400177733607151962076895397045642973920922179653867 (by decide +kernel)

theorem N0256 : CoverNode space [80, 96, 192] 3 [(136, 3), (130, 1), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1059882733042080732227396398249682869937899887133382 (by decide +kernel)

theorem N0257 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 136 2 [(130, 1), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0254,N0255,N0256,True.intro⟩

theorem N0258 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 281746306145930512807642237944438087149743463095255472 (by decide +kernel)

theorem N0259 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0253,N0257,N0258,True.intro⟩

theorem N0260 : CoverNode space [80, 96, 192] 2 [(136, 0), (130, 0), (66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 264689102826496534889400811902265530484124343893123959 (by decide +kernel)

theorem N0261 : CoverNode space [80, 96, 192] 2 [(136, 1), (130, 0), (66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1695705036217872289151970079639320110937242319320656 (by decide +kernel)

theorem N0262 : CoverNode space [80, 96, 192] 2 [(136, 2), (130, 0), (66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1696498567677708282668192922697524394618082429468772 (by decide +kernel)

theorem N0263 : CoverNode space [80, 96, 192] 3 [(136, 3), (130, 0), (66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1283059617184806935250620139576830286907211131301900 (by decide +kernel)

theorem N0264 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 136 2 [(130, 0), (66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0260,N0261,N0262,N0263,True.intro⟩

theorem N0265 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1000571530524359001803261127981430588403501492357823 (by decide +kernel)

theorem N0266 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0264,N0265,True.intro⟩

theorem N0267 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 259092570023983365255333533866125134122087695225943177 (by decide +kernel)

theorem N0268 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1701192909080880837320182377988064450046385481335505 (by decide +kernel)

theorem N0269 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1604377123993275208267245461075292976719342030196369 (by decide +kernel)

theorem N0270 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0267,N0268,N0269,True.intro⟩

end EFLOuterBoxes.S17
