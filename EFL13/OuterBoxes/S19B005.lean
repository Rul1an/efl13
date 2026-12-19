module
public import EFL13.OuterBoxes.S19B004
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S19
theorem N0079 : CoverNode space [36, 132, 72, 136, 48, 144] 2 [(12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 36 2 [(12, 2), (130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0071,N0074,N0078,True.intro⟩

theorem N0080 : CoverNode space [12, 36, 132, 72, 136, 48, 144] 1 [(130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 1 [(130, 0), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0060,N0067,N0079,True.intro⟩

theorem N0081 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 0), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 3676983953262162740403487258104528362427568073112374582246 (by decide +kernel)

theorem N0082 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 0), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 24745241903749018071748194269994133863129339191923300587 (by decide +kernel)

theorem N0083 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 0), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40296495192708649144704450710184766091994529103414039346 (by decide +kernel)

theorem N0084 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 0), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 0), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0081,N0082,N0083,True.intro⟩

theorem N0085 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 1), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 26753584568880681748019974591696185906396820696797444062 (by decide +kernel)

theorem N0086 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 1), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 201928706151917054550784099751055355285419524268834385 (by decide +kernel)

theorem N0087 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 1), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 1), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0085,N0086,True.intro⟩

theorem N0088 : CoverNode space [72, 136, 48, 144] 2 [(132, 0), (36, 2), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 44182374575626422649945647750909262025875418304293844592 (by decide +kernel)

theorem N0089 : CoverNode space [72, 136, 48, 144] 2 [(132, 1), (36, 2), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 237903030459354179063577396313690538684321392023237513 (by decide +kernel)

theorem N0090 : CoverNode space [72, 136, 48, 144] 3 [(132, 3), (36, 2), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 248463342948722161453746700230126420549120244925296721 (by decide +kernel)

theorem N0091 : CoverNode space [132, 72, 136, 48, 144] 2 [(36, 2), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(36, 2), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0088,N0089,N0090,True.intro⟩

theorem N0092 : CoverNode space [72, 136, 48, 144] 3 [(132, 0), (36, 3), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 40358455124390743946335247511582766249171712199557796436 (by decide +kernel)

theorem N0093 : CoverNode space [72, 136, 48, 144] 3 [(132, 1), (36, 3), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 238807426771542863553722586286900803273105981243585771 (by decide +kernel)

theorem N0094 : CoverNode space [72, 136, 48, 144] 4 [(132, 4), (36, 3), (12, 0), (130, 2), (66, 1), (18, 0), (225, 0), (84, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 284014955182141835865735997819356945825051295828035292 (by decide +kernel)

end EFLOuterBoxes.S19
