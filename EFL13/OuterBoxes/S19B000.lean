module
public import EFL13.Outer8.EnvelopeCover
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
def space : List Nat := [7, 25, 42, 84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144]
theorem bound : ∀ m ∈ space, m < 256 := by decide +kernel
theorem sizes : ∀ m ∈ space, 2 ≤ (decode 8 m).card := by decide +kernel

theorem N0000 : CoverNode space [72, 136, 48, 144] 0 [(132, 0), (36, 0), (12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 193364324880341641872111963291377342276822852122456477892298340 (by decide +kernel)

theorem N0001 : CoverNode space [72, 136, 48, 144] 1 [(132, 1), (36, 0), (12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 934006923872565973837520002507859935196923118349727798340348 (by decide +kernel)

theorem N0002 : CoverNode space [132, 72, 136, 48, 144] 0 [(36, 0), (12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 0 [(36, 0), (12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0000,N0001,True.intro⟩

theorem N0003 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 1), (12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 763048723664896283606811349425442905618228660019629829716516 (by decide +kernel)

theorem N0004 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 1), (12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3768912566780943663942365997467403580742831185196176102816 (by decide +kernel)

theorem N0005 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 1), (12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 1), (12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0003,N0004,True.intro⟩

theorem N0006 : CoverNode space [36, 132, 72, 136, 48, 144] 0 [(12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 0 [(12, 0), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0002,N0005,True.intro⟩

theorem N0007 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 0), (12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 870314236807046898316394830293582558309328018493188556770930 (by decide +kernel)

theorem N0008 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 0), (12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3761184176886983606075043557462611671810045679865552508032 (by decide +kernel)

theorem N0009 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 0), (12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 0), (12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0007,N0008,True.intro⟩

theorem N0010 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6794722211591366500359899654552544003645153541880443026699 (by decide +kernel)

theorem N0011 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26131481064975587385816012697642587539057953213862912580 (by decide +kernel)

theorem N0012 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0010,N0011,True.intro⟩

theorem N0013 : CoverNode space [36, 132, 72, 136, 48, 144] 1 [(12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 1 [(12, 1), (130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0009,N0012,True.intro⟩

theorem N0014 : CoverNode space [12, 36, 132, 72, 136, 48, 144] 0 [(130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 0 [(130, 0), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0006,N0013,True.intro⟩

end EFLOuterBoxes.S19
