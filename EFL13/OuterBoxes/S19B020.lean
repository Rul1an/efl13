module
public import EFL13.OuterBoxes.S19B019
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0319 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 2), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 2), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0317,N0318,True.intro⟩

theorem N0320 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 935234402890294468196142615742681132728944015981212 (by decide +kernel)

theorem N0321 : CoverNode space [72, 136, 48, 144] 3 [(132, 2), (36, 3), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 9383669657612447434113405533182151145982585068111 (by decide +kernel)

theorem N0322 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10005193759061492888778500320264801891356077214464 (by decide +kernel)

theorem N0323 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0320,N0321,N0322,True.intro⟩

theorem N0324 : CoverNode space [72, 136, 48, 144] 4 [(132, 0), (36, 4), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728966588605379935385475611817312136090142288189508 (by decide +kernel)

theorem N0325 : CoverNode space [72, 136, 48, 144] 4 [(132, 2), (36, 4), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10230571532005227003974244117761480423814390954985 (by decide +kernel)

theorem N0326 : CoverNode space [72, 136, 48, 144] 5 [(132, 5), (36, 4), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6824751881081857372101030786242974556721393223739 (by decide +kernel)

theorem N0327 : CoverNode space [132, 72, 136, 48, 144] 4 [(36, 4), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(36, 4), (12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0324,N0325,N0326,True.intro⟩

theorem N0328 : CoverNode space [36, 132, 72, 136, 48, 144] 3 [(12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 3 [(12, 1), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0316,N0319,N0323,N0327,True.intro⟩

theorem N0329 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 0), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 259721718811220103300966870075993295772472895877205574 (by decide +kernel)

theorem N0330 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 0), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1536814904208402978112223488932676446238118333175792 (by decide +kernel)

theorem N0331 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 0), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1730314878344363100929607866486377492273026363220853 (by decide +kernel)

theorem N0332 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 0), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 0), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0329,N0330,N0331,True.intro⟩

theorem N0333 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 1), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 915397118795418263434560393979368256902822586160553 (by decide +kernel)

theorem N0334 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 1), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243217240603962575754356535620479139137168876693 (by decide +kernel)

end EFLOuterBoxes.S19
