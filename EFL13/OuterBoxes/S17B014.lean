module
public import EFL13.OuterBoxes.S17B013
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
theorem N0223 : CoverNode space [18, 66, 130, 136, 80, 96, 192] 2 [(129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 2 [(129, 2), (65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0181,N0191,N0206,N0222,True.intro⟩

theorem N0224 : CoverNode space [129, 18, 66, 130, 136, 80, 96, 192] 1 [(65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 129 1 [(65, 0), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0165,N0223,True.intro⟩

theorem N0225 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8050697702083703305161021755896185431655546469546963042792 (by decide +kernel)

theorem N0226 : CoverNode space [136, 80, 96, 192] 2 [(130, 1), (66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 21211505926966926540950008090925860834362976562830337959 (by decide +kernel)

theorem N0227 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 43763857294455255735611667665013543529966103689731039941 (by decide +kernel)

theorem N0228 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 48748030080196977181809043971277545163855966659335234870 (by decide +kernel)

theorem N0229 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 0), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0225,N0226,N0227,N0228,True.intro⟩

theorem N0230 : CoverNode space [80, 96, 192] 2 [(136, 0), (130, 0), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 48563622650032454300404953772095535955010510137058932793 (by decide +kernel)

theorem N0231 : CoverNode space [80, 96, 192] 2 [(136, 1), (130, 0), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 264054526184006281505152367210741834950434118770629459 (by decide +kernel)

theorem N0232 : CoverNode space [80, 96, 192] 2 [(136, 2), (130, 0), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 263920419367294003914261878565359093670425774928928013 (by decide +kernel)

theorem N0233 : CoverNode space [80, 96, 192] 3 [(136, 3), (130, 0), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 262763506408295264425517253807803769743383104681305612 (by decide +kernel)

theorem N0234 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 136 2 [(130, 0), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0230,N0231,N0232,N0233,True.intro⟩

theorem N0235 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 261203252405330586325094993762441090140093341319603095 (by decide +kernel)

theorem N0236 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 169096588658616671013703897706048869940366513043417713 (by decide +kernel)

theorem N0237 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 1), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0234,N0235,N0236,True.intro⟩

theorem N0238 : CoverNode space [136, 80, 96, 192] 3 [(130, 0), (66, 3), (18, 0), (129, 0), (65, 2), (33, 1), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47615125742276363066041675316495111253647749876040271269 (by decide +kernel)

end EFLOuterBoxes.S17
