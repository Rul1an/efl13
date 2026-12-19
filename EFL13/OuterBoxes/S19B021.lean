module
public import EFL13.OuterBoxes.S19B020
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0335 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 1), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 1), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0333,N0334,True.intro⟩

theorem N0336 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 933065014156427084380447655530994534814422103789306 (by decide +kernel)

theorem N0337 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5127010007765859565432703087817645014052010746846 (by decide +kernel)

theorem N0338 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10243578264995134815227193107409199402404358529817 (by decide +kernel)

theorem N0339 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0336,N0337,N0338,True.intro⟩

theorem N0340 : CoverNode space [72, 136, 48, 144] 4 [(132, 0), (36, 4), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1731267723795462344133975791148312891859697934937279 (by decide +kernel)

theorem N0341 : CoverNode space [72, 136, 48, 144] 4 [(132, 1), (36, 4), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10244187714688767362067127282554180005330371947954 (by decide +kernel)

theorem N0342 : CoverNode space [72, 136, 48, 144] 5 [(132, 5), (36, 4), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8276868226945811374299553013660061461084376777356 (by decide +kernel)

theorem N0343 : CoverNode space [132, 72, 136, 48, 144] 4 [(36, 4), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 4 [(36, 4), (12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0340,N0341,N0342,True.intro⟩

theorem N0344 : CoverNode space [36, 132, 72, 136, 48, 144] 3 [(12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 3 [(12, 2), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0332,N0335,N0339,N0343,True.intro⟩

theorem N0345 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 0), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 213578912591161383872067926054351273352103794286656380 (by decide +kernel)

theorem N0346 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 0), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1603518249118948490843043903994673141433032298122734 (by decide +kernel)

theorem N0347 : CoverNode space [72, 136, 48, 144] 3 [(132, 2), (36, 0), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1536922619640314062400663155159457988566265307747482 (by decide +kernel)

theorem N0348 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 0), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1730314877818011022203345553827338366231964515842131 (by decide +kernel)

theorem N0349 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 0), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 0), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0345,N0346,N0347,N0348,True.intro⟩

theorem N0350 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 1), (12, 3), (130, 3), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1410560749736648790165808262663901559923415646198468 (by decide +kernel)

end EFLOuterBoxes.S19
