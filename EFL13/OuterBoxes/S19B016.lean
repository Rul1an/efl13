module
public import EFL13.OuterBoxes.S19B015
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0255 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0252,N0253,N0254,True.intro⟩

theorem N0256 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 1), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0248,N0251,N0255,True.intro⟩

theorem N0257 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22063652500036682555322060535690240617947037724219533710 (by decide +kernel)

theorem N0258 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 0), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 214246107455502128803385487419696417392806824521295606 (by decide +kernel)

theorem N0259 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 264958419649376157030950664096679920399773058328773885 (by decide +kernel)

theorem N0260 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0257,N0258,N0259,True.intro⟩

theorem N0261 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 1), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 290675804042253333860080293699514495425778231589269822 (by decide +kernel)

theorem N0262 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 1), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1134621975035269748244555777200760571933233521689405 (by decide +kernel)

theorem N0263 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 1), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 1), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0261,N0262,True.intro⟩

theorem N0264 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 259197381170040088012218785701483840624595105115399997 (by decide +kernel)

theorem N0265 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1439013857813400366111203658250210691331554219704331 (by decide +kernel)

theorem N0266 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1731164727113987391516585180347079600489554694163439 (by decide +kernel)

theorem N0267 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0264,N0265,N0266,True.intro⟩

theorem N0268 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 2), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0260,N0263,N0267,True.intro⟩

theorem N0269 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 0), (12, 3), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47589091558615240518764263449821531791856701920080450078 (by decide +kernel)

theorem N0270 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 0), (12, 3), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 249093284845758248312068725949677439912578152143433815 (by decide +kernel)

end EFLOuterBoxes.S19
