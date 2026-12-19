module
public import EFL13.OuterBoxes.S16B017
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0287 : CoverNode space [80, 144, 96, 160] 4 [(130, 2), (66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6342707181168908131534940827417190287333725602718 (by decide +kernel)

theorem N0288 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6637356067560307490191632572826242024814710301177 (by decide +kernel)

theorem N0289 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0286,N0287,N0288,True.intro⟩

theorem N0290 : CoverNode space [66, 130, 80, 144, 96, 160] 3 [(18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0281,N0285,N0289,True.intro⟩

theorem N0291 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135301662346354647396731384295922200408664252435940795 (by decide +kernel)

theorem N0292 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1144994175934441188695098707843959464174173193145274 (by decide +kernel)

theorem N0293 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728173700936855402009608749297468847450193638949108 (by decide +kernel)

theorem N0294 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0291,N0292,N0293,True.intro⟩

theorem N0295 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 1), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1532003203799677806391274992606367972162823605482317 (by decide +kernel)

theorem N0296 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 1), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6342707181015271912294354632145891643673451601730 (by decide +kernel)

theorem N0297 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 1), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 1), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0295,N0296,True.intro⟩

theorem N0298 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 914513364821639253234291967518890741087436313441373 (by decide +kernel)

theorem N0299 : CoverNode space [80, 144, 96, 160] 3 [(130, 1), (66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5120870622752591811728654917725415909081438155064 (by decide +kernel)

theorem N0300 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10230541786374771660490985460336724812042066176883 (by decide +kernel)

theorem N0301 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0298,N0299,N0300,True.intro⟩

theorem N0302 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1604382792559379756606057766113738924695627024497443 (by decide +kernel)

end EFLOuterBoxes.S16
