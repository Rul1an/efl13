module
public import EFL13.OuterBoxes.S16B016
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
theorem N0271 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0267,N0268,N0269,N0270,True.intro⟩

theorem N0272 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 285747048094612204659871179998825699133370010894229118 (by decide +kernel)

theorem N0273 : CoverNode space [80, 144, 96, 160] 4 [(130, 1), (66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1690810935788168323660817131535433230993993976619026 (by decide +kernel)

theorem N0274 : CoverNode space [80, 144, 96, 160] 4 [(130, 2), (66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1728173700621119315652729064049105298890549888830004 (by decide +kernel)

theorem N0275 : CoverNode space [80, 144, 96, 160] 5 [(130, 5), (66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1034485759765370341461732822111567245790902691794272 (by decide +kernel)

theorem N0276 : CoverNode space [130, 80, 144, 96, 160] 4 [(66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0272,N0273,N0274,N0275,True.intro⟩

theorem N0277 : CoverNode space [66, 130, 80, 144, 96, 160] 3 [(18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 0), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0262,N0266,N0271,N0276,True.intro⟩

theorem N0278 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 127255253307888749699754811018439579579803749113147243 (by decide +kernel)

theorem N0279 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1668545566860024184815142327301923067923980517949605 (by decide +kernel)

theorem N0280 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1680561813320034446313157117905308371780242670356723 (by decide +kernel)

theorem N0281 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0278,N0279,N0280,True.intro⟩

theorem N0282 : CoverNode space [80, 144, 96, 160] 3 [(130, 0), (66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 802009213471643878066414079941846440113369104200193 (by decide +kernel)

theorem N0283 : CoverNode space [80, 144, 96, 160] 3 [(130, 2), (66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8341196588848898672776848892143634438752655875869 (by decide +kernel)

theorem N0284 : CoverNode space [80, 144, 96, 160] 4 [(130, 4), (66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10005160069906563151683295518586227713604549058943 (by decide +kernel)

theorem N0285 : CoverNode space [130, 80, 144, 96, 160] 3 [(66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0282,N0283,N0284,True.intro⟩

theorem N0286 : CoverNode space [80, 144, 96, 160] 4 [(130, 0), (66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 937816366090070897555837894334290026933351607802255 (by decide +kernel)

end EFLOuterBoxes.S16
