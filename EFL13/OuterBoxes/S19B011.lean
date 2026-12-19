module
public import EFL13.OuterBoxes.S19B010
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0175 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 1), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 225649256416827494681718488761050236726397284075956228 (by decide +kernel)

theorem N0176 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 1), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 1), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0174,N0175,True.intro⟩

theorem N0177 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45022068794664617327663221558116188612348560343874456504 (by decide +kernel)

theorem N0178 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 2), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 261193053805836389943885242188700991198408988924473809 (by decide +kernel)

theorem N0179 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 238436279428535937380126762628765864797397745170417218 (by decide +kernel)

theorem N0180 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0177,N0178,N0179,True.intro⟩

theorem N0181 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40062879793379271989712969091734653674647081670987875681 (by decide +kernel)

theorem N0182 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 237058460315853680412502763749079495190438644363614575 (by decide +kernel)

theorem N0183 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 290947245902349418072657994411289680555035930284025300 (by decide +kernel)

theorem N0184 : CoverNode space [132, 72, 136, 48, 144] 3 [(36, 3), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(36, 3), (12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0181,N0182,N0183,True.intro⟩

theorem N0185 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 0), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0173,N0176,N0180,N0184,True.intro⟩

theorem N0186 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 25767012056196247262367542583616132487373724706795714977 (by decide +kernel)

theorem N0187 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 197929307589738822358071127409532429765120523034376548 (by decide +kernel)

theorem N0188 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0186,N0187,True.intro⟩

theorem N0189 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 260790747439917820746644408749240955024354732268135569 (by decide +kernel)

theorem N0190 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 1), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728032619059786146179779290123443084460066762876890 (by decide +kernel)

end EFLOuterBoxes.S19
