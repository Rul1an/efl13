module
public import EFL13.OuterBoxes.S16B014
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0239 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1605170653656438816394497156968287624838565706772732 (by decide +kernel)

theorem N0240 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0237,N0238,N0239,True.intro⟩

theorem N0241 : CoverNode space [66, 130, 80, 144, 96, 160] 2 [(18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 2 [(18, 2), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0233,N0236,N0240,True.intro⟩

theorem N0242 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 0), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 49038959237191088581353147887328212966229989168302000638 (by decide +kernel)

theorem N0243 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 0), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 133796961990895408012405739607115184872166693995814007 (by decide +kernel)

theorem N0244 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 0), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 244027947802889942678746716314425185688069476181844704 (by decide +kernel)

theorem N0245 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 0), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292061355432541316600710615432115215911224694323622290 (by decide +kernel)

theorem N0246 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 0), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0242,N0243,N0244,N0245,True.intro⟩

theorem N0247 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 1), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 222612103374816011022287330061263802819791435916516219 (by decide +kernel)

theorem N0248 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 1), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 912315790503261965677681297141964957944673942870657 (by decide +kernel)

theorem N0249 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 1), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690872052103630914543315976166844510640133983680858 (by decide +kernel)

theorem N0250 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 1), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 1), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0247,N0248,N0249,True.intro⟩

theorem N0251 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 4), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 248486955842030641766186301724967891477193240448435723 (by decide +kernel)

theorem N0252 : CoverNode space [80, 144, 96, 160] 4 [(130, 1), (66, 4), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690872051446068361432275057473507774696858600787186 (by decide +kernel)

theorem N0253 : CoverNode space [80, 144, 96, 160] 4 [(130, 2), (66, 4), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1605170653922867015197067053362850081091343856779375 (by decide +kernel)

theorem N0254 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 4), (18, 3), (129, 0), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 483056470613897650867437774913836404672756479354694 (by decide +kernel)

end EFLOuterBoxes.S16
