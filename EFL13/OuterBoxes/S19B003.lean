module
public import EFL13.OuterBoxes.S19B002
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0047 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 0), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 731977396166138610857905083197576142529608765805418549707140 (by decide +kernel)

theorem N0048 : CoverNode space [72, 136, 48, 144] 1 [(132, 1), (36, 0), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3878195302335327603916831470400446107999017861949513366022 (by decide +kernel)

theorem N0049 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 0), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4877596317404081145586401019012962511768716942091922364540 (by decide +kernel)

theorem N0050 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 0), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 0), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0047,N0048,N0049,True.intro⟩

theorem N0051 : CoverNode space [136, 48, 144] 1 [(72, 0), (132, 0), (36, 1), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 7397584469278732619559096616302128766035950314358514744111 (by decide +kernel)

theorem N0052 : CoverNode space [136, 48, 144] 2 [(72, 2), (132, 0), (36, 1), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 39682149733458111054218499493818901557491588939045967446 (by decide +kernel)

theorem N0053 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 1), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 72 1 [(132, 0), (36, 1), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0051,N0052,True.intro⟩

theorem N0054 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 1), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26753594091258164828309455845610624661512614651349645318 (by decide +kernel)

theorem N0055 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 1), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 1), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0053,N0054,True.intro⟩

theorem N0056 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4852866355362599896296710547938344008943422800435821825379 (by decide +kernel)

theorem N0057 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 2), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45814195844770992341336911956320471540109650432246632986 (by decide +kernel)

theorem N0058 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 41990304958334045285240415703689679326388254842351383526 (by decide +kernel)

theorem N0059 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0056,N0057,N0058,True.intro⟩

theorem N0060 : CoverNode space [36, 132, 72, 136, 48, 144] 1 [(12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 1 [(12, 0), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0050,N0055,N0059,True.intro⟩

theorem N0061 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 0), (12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3824530210296593493533479053043389773427364070045432181758 (by decide +kernel)

theorem N0062 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 0), (12, 1), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26063088414012206225620101895459126014225362212137558323 (by decide +kernel)

end EFLOuterBoxes.S19
