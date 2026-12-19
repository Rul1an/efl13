module
public import EFL13.Outer8.EnvelopeCover
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S16
def space : List Nat := [7, 25, 42, 52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160]
theorem bound : ∀ m ∈ space, m < 256 := by decide +kernel
theorem sizes : ∀ m ∈ space, 2 ≤ (decode 8 m).card := by decide +kernel

theorem N0000 : CoverNode space [80, 144, 96, 160] 0 [(130, 0), (66, 0), (18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 147756982668697149970267937021315559113688381891584985502857347 (by decide +kernel)

theorem N0001 : CoverNode space [80, 144, 96, 160] 1 [(130, 1), (66, 0), (18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 932421890777800430950546617021871335398562886276231184904029 (by decide +kernel)

theorem N0002 : CoverNode space [130, 80, 144, 96, 160] 0 [(66, 0), (18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 0 [(66, 0), (18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0000,N0001,True.intro⟩

theorem N0003 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 1), (18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 730461798432630119503288291089924434347925803129549590678929 (by decide +kernel)

theorem N0004 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 1), (18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3684325373055409431220534730674819144358167760414480030115 (by decide +kernel)

theorem N0005 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 1), (18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 1), (18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0003,N0004,True.intro⟩

theorem N0006 : CoverNode space [66, 130, 80, 144, 96, 160] 0 [(18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 0 [(18, 0), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0002,N0005,True.intro⟩

theorem N0007 : CoverNode space [80, 144, 96, 160] 1 [(130, 0), (66, 0), (18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 871050204823530432679881816756289564553530024140036180311076 (by decide +kernel)

theorem N0008 : CoverNode space [80, 144, 96, 160] 2 [(130, 2), (66, 0), (18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3782945380530429276175104438442613050735498411475742905772 (by decide +kernel)

theorem N0009 : CoverNode space [130, 80, 144, 96, 160] 1 [(66, 0), (18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 1 [(66, 0), (18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0007,N0008,True.intro⟩

theorem N0010 : CoverNode space [80, 144, 96, 160] 2 [(130, 0), (66, 2), (18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6770520717672701165064569211289316533403816138094121185240 (by decide +kernel)

theorem N0011 : CoverNode space [80, 144, 96, 160] 3 [(130, 3), (66, 2), (18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 25630976843375417359120113272374230156476318854981883970 (by decide +kernel)

theorem N0012 : CoverNode space [130, 80, 144, 96, 160] 2 [(66, 2), (18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 130 2 [(66, 2), (18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0010,N0011,True.intro⟩

theorem N0013 : CoverNode space [66, 130, 80, 144, 96, 160] 1 [(18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 66 1 [(18, 1), (129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0009,N0012,True.intro⟩

theorem N0014 : CoverNode space [18, 66, 130, 80, 144, 96, 160] 0 [(129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 18 0 [(129, 0), (65, 0), (33, 0), (204, 0), (52, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0006,N0013,True.intro⟩

end EFLOuterBoxes.S16
