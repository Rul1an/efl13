module
public import EFL13.OuterBoxes.S20B022
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0367 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0363,N0364,N0365,N0366,True.intro⟩

theorem N0368 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 0), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0354,N0358,N0362,N0367,True.intro⟩

theorem N0369 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 0), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 30022016111947447412941679718788011679655982664464737728 (by decide +kernel)

theorem N0370 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 226298975446568546479247045712014614494870541812288490 (by decide +kernel)

theorem N0371 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 0), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 134187552843746865252555331161530317092608996584411783 (by decide +kernel)

theorem N0372 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 0), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 0), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0369,N0370,N0371,True.intro⟩

theorem N0373 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 1), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 237037959224309718960946109924136131979270053626554332 (by decide +kernel)

theorem N0374 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 922861489910739060158002037380715621438104016335514 (by decide +kernel)

theorem N0375 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 1), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1133134245368482697727742649429622414661024062721652 (by decide +kernel)

theorem N0376 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 1), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 1), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0373,N0374,N0375,True.intro⟩

theorem N0377 : CoverNode space [72, 136, 144, 160] 2 [(132, 0), (12, 2), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 158303769126272351760338005262142797191788138858688198 (by decide +kernel)

theorem N0378 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1175940510761457074002606593467666615573862877388576 (by decide +kernel)

theorem N0379 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0377,N0378,True.intro⟩

theorem N0380 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 132444957755798219435989956895298527521130229814924295 (by decide +kernel)

theorem N0381 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 783923023198086858220461345441991819230068910958384 (by decide +kernel)

theorem N0382 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 1), (66, 0), (18, 2), (33, 1), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1700954574879788341242547906153121800135372997098241 (by decide +kernel)

end EFLOuterBoxes.S20
