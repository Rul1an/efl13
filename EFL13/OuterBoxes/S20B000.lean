module
public import EFL13.Outer8.EnvelopeCover
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
def space : List Nat := [7, 25, 42, 116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160]
theorem bound : ∀ m ∈ space, m < 256 := by decide +kernel
theorem sizes : ∀ m ∈ space, 2 ≤ (decode 8 m).card := by decide +kernel

theorem N0000 : CoverNode space [136, 144, 160] 0 [(72, 0), (132, 0), (12, 0), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 196190321753493406224968274434856430491889963553878326557019225 (by decide +kernel)

theorem N0001 : CoverNode space [136, 144, 160] 1 [(72, 1), (132, 0), (12, 0), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 971290440007498355759178322804138310939091337232703195790903 (by decide +kernel)

theorem N0002 : CoverNode space [72, 136, 144, 160] 0 [(132, 0), (12, 0), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 72 0 [(132, 0), (12, 0), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0000,N0001,True.intro⟩

theorem N0003 : CoverNode space [72, 136, 144, 160] 1 [(132, 1), (12, 0), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 980992432663413264663032651720243124770019538338405765336449 (by decide +kernel)

theorem N0004 : CoverNode space [132, 72, 136, 144, 160] 0 [(12, 0), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 0 [(12, 0), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0002,N0003,True.intro⟩

theorem N0005 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 1), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 815940365423207005341717206801969238591618559187603053844311 (by decide +kernel)

theorem N0006 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 1), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5168644952522010333202947732823637711367729558596156194019 (by decide +kernel)

theorem N0007 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 1), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 1), (130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0005,N0006,True.intro⟩

theorem N0008 : CoverNode space [12, 132, 72, 136, 144, 160] 0 [(130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 0 [(130, 0), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0004,N0007,True.intro⟩

theorem N0009 : CoverNode space [136, 144, 160] 1 [(72, 0), (132, 0), (12, 0), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 815475974948335582533071404883626000881983277901409939846449 (by decide +kernel)

theorem N0010 : CoverNode space [136, 144, 160] 1 [(72, 1), (132, 0), (12, 0), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5168276726234162533706674962587699351165521879085874235438 (by decide +kernel)

theorem N0011 : CoverNode space [136, 144, 160] 2 [(72, 2), (132, 0), (12, 0), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6788855675989700002686129664311084088271352052029654813599 (by decide +kernel)

theorem N0012 : CoverNode space [72, 136, 144, 160] 1 [(132, 0), (12, 0), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 72 1 [(132, 0), (12, 0), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0009,N0010,N0011,True.intro⟩

theorem N0013 : CoverNode space [72, 136, 144, 160] 2 [(132, 2), (12, 0), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6413849402027172039424012885664188819685900627639014396776 (by decide +kernel)

theorem N0014 : CoverNode space [132, 72, 136, 144, 160] 1 [(12, 0), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(12, 0), (130, 1), (66, 0), (18, 0), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0012,N0013,True.intro⟩

end EFLOuterBoxes.S20
