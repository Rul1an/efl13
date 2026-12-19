module
public import EFL13.OuterBoxes.S17B019
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0319 : CoverNode space [130, 136, 80, 96, 192] 4 [(66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 4 [(66, 4), (18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0316,N0317,N0318,True.intro⟩

theorem N0320 : CoverNode space [66, 130, 136, 80, 96, 192] 3 [(18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 3 [(18, 1), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0311,N0315,N0319,True.intro⟩

theorem N0321 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 133683473603850236234150427453868620168547966776540422 (by decide +kernel)

theorem N0322 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 752989664708028031747721360172647478958912964662463 (by decide +kernel)

theorem N0323 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 799808047163150411704218407490732167661098049879920 (by decide +kernel)

theorem N0324 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 0), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0321,N0322,N0323,True.intro⟩

theorem N0325 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 1), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1000571479231296489134939950919779904928060552340479 (by decide +kernel)

theorem N0326 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 1), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6164694429887229974603442502358787625813059052873 (by decide +kernel)

theorem N0327 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 1), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 1), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0325,N0326,True.intro⟩

theorem N0328 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1667137906315477857377843081588918592851113254777356 (by decide +kernel)

theorem N0329 : CoverNode space [136, 80, 96, 192] 3 [(130, 1), (66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 9493055906859751133956731325043927876339279193111 (by decide +kernel)

theorem N0330 : CoverNode space [136, 80, 96, 192] 4 [(130, 4), (66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 10225846345479847712617513125002860401929526302982 (by decide +kernel)

theorem N0331 : CoverNode space [130, 136, 80, 96, 192] 3 [(66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 3 [(66, 3), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0328,N0329,N0330,True.intro⟩

theorem N0332 : CoverNode space [136, 80, 96, 192] 4 [(130, 0), (66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1666344401261503117976530777672147872200772995082962 (by decide +kernel)

theorem N0333 : CoverNode space [136, 80, 96, 192] 4 [(130, 1), (66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 9822039574881050995430837068500786586155499355792 (by decide +kernel)

theorem N0334 : CoverNode space [136, 80, 96, 192] 5 [(130, 5), (66, 4), (18, 2), (129, 3), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6913334090027166319300793807497777774217402869532 (by decide +kernel)

end EFLOuterBoxes.S17
