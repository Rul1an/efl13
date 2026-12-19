module
public import EFL13.OuterBoxes.S20B005
@[expose] public section
open EFLOuter8 EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace EFLOuterBoxes.S20
theorem N0095 : CoverNode space [72, 136, 144, 160] 2 [(132, 1), (12, 2), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 180349672349318136953873654293324869224715616064535036 (by decide +kernel)

theorem N0096 : CoverNode space [72, 136, 144, 160] 3 [(132, 3), (12, 2), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 191499687473192006198044941232386263678127985043034629 (by decide +kernel)

theorem N0097 : CoverNode space [132, 72, 136, 144, 160] 2 [(12, 2), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 2 [(12, 2), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0094,N0095,N0096,True.intro⟩

theorem N0098 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 3), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 36095104315123673540790801279629857092405139800136683530 (by decide +kernel)

theorem N0099 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 3), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 200282981989274065801921492428228114321316134853173066 (by decide +kernel)

theorem N0100 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 3), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 214163739136542596986658660963450662664364325284783628 (by decide +kernel)

theorem N0101 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 3), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 292289168464290810936206064607458065262849648188945000 (by decide +kernel)

theorem N0102 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 3), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 3), (130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0098,N0099,N0100,N0101,True.intro⟩

theorem N0103 : CoverNode space [12, 132, 72, 136, 144, 160] 2 [(130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 12 2 [(130, 0), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0089,N0093,N0097,N0102,True.intro⟩

theorem N0104 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 0), (130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 47630302920100573828186329061182927226891671229388410740 (by decide +kernel)

theorem N0105 : CoverNode space [72, 136, 144, 160] 3 [(132, 1), (12, 0), (130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 126994313319088178566259258363950963275409389250864848 (by decide +kernel)

theorem N0106 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 0), (130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135796834646278674425407093024611495909748237790789291 (by decide +kernel)

theorem N0107 : CoverNode space [72, 136, 144, 160] 4 [(132, 4), (12, 0), (130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 135786518842220804210534388840033158381410722598263043 (by decide +kernel)

theorem N0108 : CoverNode space [132, 72, 136, 144, 160] 3 [(12, 0), (130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  apply node_split 132 3 [(12, 0), (130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] [0, 1, 2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨N0104,N0105,N0106,N0107,True.intro⟩

theorem N0109 : CoverNode space [72, 136, 144, 160] 3 [(132, 0), (12, 1), (130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 126998157783752286827847245985069892625979313782696170 (by decide +kernel)

theorem N0110 : CoverNode space [72, 136, 144, 160] 3 [(132, 2), (12, 1), (130, 3), (66, 2), (18, 1), (33, 0), (193, 0), (116, 0), (42, 0), (25, 0), (7, 0)] := by
  exact stop bound sizes (by decide +kernel) 1721514886587923066852861475916943939061031503594367 (by decide +kernel)

end EFLOuterBoxes.S20
