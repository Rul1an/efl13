module
public import EFL13.Outer8.EnvelopeCover
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S17
def space : List Nat := [7, 25, 42, 76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192]
theorem bound : ∀ m ∈ space, m < 256 := by decide +kernel
theorem sizes : ∀ m ∈ space, 2 ≤ (decode 8 m).card := by decide +kernel

theorem N0000 : CoverNode space [136, 80, 96, 192] 0 [(130, 0), (66, 0), (18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 107711982514496532494849371069580984632442484050171911823030398 (by decide +kernel)

theorem N0001 : CoverNode space [136, 80, 96, 192] 1 [(130, 1), (66, 0), (18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 921762080550047960741433122567837165849095179079679730874639 (by decide +kernel)

theorem N0002 : CoverNode space [130, 136, 80, 96, 192] 0 [(66, 0), (18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 0 [(66, 0), (18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0000,N0001,True.intro⟩

theorem N0003 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 1), (18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 841128488719555091361139174978631504769857484618997226319723 (by decide +kernel)

theorem N0004 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 1), (18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3675245805207796911487534395245404071212184819681995022635 (by decide +kernel)

theorem N0005 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 1), (18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 1), (18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0003,N0004,True.intro⟩

theorem N0006 : CoverNode space [66, 130, 136, 80, 96, 192] 0 [(18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 0 [(18, 0), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0002,N0005,True.intro⟩

theorem N0007 : CoverNode space [136, 80, 96, 192] 1 [(130, 0), (66, 0), (18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 718959637984224323571072165473152157289176759662215157442745 (by decide +kernel)

theorem N0008 : CoverNode space [136, 80, 96, 192] 2 [(130, 2), (66, 0), (18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 5119695551990194052214522507623640203040441081446375975542 (by decide +kernel)

theorem N0009 : CoverNode space [130, 136, 80, 96, 192] 1 [(66, 0), (18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0007,N0008,True.intro⟩

theorem N0010 : CoverNode space [136, 80, 96, 192] 2 [(130, 0), (66, 2), (18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 8061304726026005475646167500591100649338960510645584015332 (by decide +kernel)

theorem N0011 : CoverNode space [136, 80, 96, 192] 3 [(130, 3), (66, 2), (18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 22634360085870331689241137643777840986902494515757476329 (by decide +kernel)

theorem N0012 : CoverNode space [130, 136, 80, 96, 192] 2 [(66, 2), (18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0010,N0011,True.intro⟩

theorem N0013 : CoverNode space [66, 130, 136, 80, 96, 192] 1 [(18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0009,N0012,True.intro⟩

theorem N0014 : CoverNode space [18, 66, 130, 136, 80, 96, 192] 0 [(129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 0 [(129, 0), (65, 0), (33, 0), (180, 0), (76, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0006,N0013,True.intro⟩

end EFLOuterBoxes.S17
