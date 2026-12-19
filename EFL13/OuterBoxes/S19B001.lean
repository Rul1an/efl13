module
public import EFL13.OuterBoxes.S19B000
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0015 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 0), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 934005835998069796168771511862552560454376588353648259865659 (by decide +kernel)

theorem N0016 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 0), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6346650498024141376403731139284761326697523835201348683431 (by decide +kernel)

theorem N0017 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 0), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 0), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0015,N0016,True.intro⟩

theorem N0018 : CoverNode space [136, 48, 144] 1 [(72, 0), (132, 0), (36, 1), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4105606541924611099227259016755053505258592169649878113910 (by decide +kernel)

theorem N0019 : CoverNode space [136, 48, 144] 1 [(72, 1), (132, 0), (36, 1), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 17936866735598489628009372713413680956723823511401403297 (by decide +kernel)

theorem N0020 : CoverNode space [136, 48, 144] 2 [(72, 2), (132, 0), (36, 1), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 18779168647642835080152275804583703151477788576380538218 (by decide +kernel)

theorem N0021 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 1), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 72 1 [(132, 0), (36, 1), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0018,N0019,N0020,True.intro⟩

theorem N0022 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 1), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26648993706344366602331982686607501409165145496414230805 (by decide +kernel)

theorem N0023 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 1), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 1), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0021,N0022,True.intro⟩

theorem N0024 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 4509894735104139367317169772020044086684869969098131353433 (by decide +kernel)

theorem N0025 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 33853982715046106432082977917556594770871045179058641163 (by decide +kernel)

theorem N0026 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0024,N0025,True.intro⟩

theorem N0027 : CoverNode space [36, 132, 72, 136, 48, 144] 1 [(12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 1 [(12, 0), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0017,N0023,N0026,True.intro⟩

theorem N0028 : CoverNode space [72, 136, 48, 144] 1 [(132, 0), (36, 0), (12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 6770288487358927802686627411022177225652879850857105191870 (by decide +kernel)

theorem N0029 : CoverNode space [72, 136, 48, 144] 2 [(132, 2), (36, 0), (12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24698410851109092627830418103162366462291756734674354705 (by decide +kernel)

theorem N0030 : CoverNode space [132, 72, 136, 48, 144] 1 [(36, 0), (12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 1 [(36, 0), (12, 1), (130, 1), (66, 0), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0028,N0029,True.intro⟩

end EFLOuterBoxes.S19
