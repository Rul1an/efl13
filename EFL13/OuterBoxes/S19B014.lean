module
public import EFL13.OuterBoxes.S19B013
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0223 : CoverNode space [36, 132, 72, 136, 48, 144] 3 [(12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 3 [(12, 3), (130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0211,N0214,N0218,N0222,True.intro⟩

theorem N0224 : CoverNode space [12, 36, 132, 72, 136, 48, 144] 2 [(130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 2), (66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0185,N0195,N0207,N0223,True.intro⟩

theorem N0225 : CoverNode space [130, 12, 36, 132, 72, 136, 48, 144] 1 [(66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0169,N0224,True.intro⟩

theorem N0226 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6747668420969151194551646832420075786817030254924068588927 (by decide +kernel)

theorem N0227 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 0), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21166075401400859868407025661477502088236053893410752746 (by decide +kernel)

theorem N0228 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 0), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 45294037416958658758990462305199408484230962294796280216 (by decide +kernel)

theorem N0229 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 49037844372425276968668698086326907452699827658918905895 (by decide +kernel)

theorem N0230 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0226,N0227,N0228,N0229,True.intro⟩

theorem N0231 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 1), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 48176643486865203442595821143395168599082269053653929065 (by decide +kernel)

theorem N0232 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 1), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 268012055721648868396393268076721509234456188413330377 (by decide +kernel)

theorem N0233 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 1), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 238384766705493645506803529440448178468065585404142850 (by decide +kernel)

theorem N0234 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 1), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 1), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0231,N0232,N0233,True.intro⟩

theorem N0235 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22607991889481667653373849024257101476582069983043823612 (by decide +kernel)

theorem N0236 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 2), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127224935140627995703499046575341607217782091198705463 (by decide +kernel)

theorem N0237 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 267640678787944932516123351465208426553867236439420054 (by decide +kernel)

theorem N0238 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 0), (130, 0), (66, 2), (18, 1), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0235,N0236,N0237,True.intro⟩

end EFLOuterBoxes.S19
