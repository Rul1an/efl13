module
public import EFL13.MixedLongDec10.Bridge
public import EFL13.MixedLongDec10.Cover
public import EFL13.MixedLongDec10.Row4_0
public import EFL13.MixedLongDec10.Row4_1
public import EFL13.MixedLongDec10.Row4_2
public import EFL13.MixedLongDec10.Row4_3
public import EFL13.MixedLongDec10.Row4_4
public import EFL13.MixedLongDec10.Row4_5
public import EFL13.MixedLongDec10.Row4_6
public import EFL13.MixedLongDec10.Row4_7
public import EFL13.MixedLongDec10.Row4_8
public import EFL13.MixedLongDec10.Row4_9
public import EFL13.MixedLongDec10.Row4_10
public import EFL13.MixedLongDec10.Row4_11
public import EFL13.MixedLongDec10.Row4_12
public import EFL13.MixedLongDec10.Row4_13
public import EFL13.MixedLongDec10.Row4_14
public import EFL13.MixedLongDec10.Row4_15
public import EFL13.MixedLongDec10.Row4_16
public import EFL13.MixedLongDec10.Row4_17
@[expose] public section

namespace EFLMixedLong
open EFLOuter
open EFL13Geometry EFL13Completion
theorem oneFive4 {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (five : count Q 5 = 1) (quads : count Q 4 = 4) : Colorable Q := by
  apply from_rows size lin (long_counts cap five quads) (by decide) tables root levels4
  intro c hc R sz lr shape
  change (((((c = 32302491789685456927 ∨ c = 29996930319882977311) ∨ c = 34590109302749151263) ∨ (c = 32302491789693616159 ∨ c = 34590109302762274847)) ∨ ((c = 32302491789691731999 ∨ c = 34590109302750183455) ∨ (c = 32302491796613111839 ∨ c = 29996930319877472287))) ∨ ((((c = 32302491789685489695 ∨ c = 32293484040674885663) ∨ c = 34590109302749954079) ∨ (c = 32302491789693812767 ∨ c = 29996930319873507359)) ∨ ((c = 32302491789691781151 ∨ c = 34590109302750740511) ∨ (c = 34590109302746021919 ∨ c = 29996930319879274527)))) at hc
  rcases hc with (((((rfl | rfl) | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl))) | ((((rfl | rfl) | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl))))
  · exact colour400 sz lr (shape.trans (by decide : (unpack 16 32302491789685456927).toFinset = core400.toFinset))
  · exact colour416 sz lr (shape.trans (by decide : (unpack 16 29996930319882977311).toFinset = core416.toFinset))
  · exact colour408 sz lr (shape.trans (by decide : (unpack 16 34590109302749151263).toFinset = core408.toFinset))
  · exact colour404 sz lr (shape.trans (by decide : (unpack 16 32302491789693616159).toFinset = core404.toFinset))
  · exact colour412 sz lr (shape.trans (by decide : (unpack 16 34590109302762274847).toFinset = core412.toFinset))
  · exact colour402 sz lr (shape.trans (by decide : (unpack 16 32302491789691731999).toFinset = core402.toFinset))
  · exact colour410 sz lr (shape.trans (by decide : (unpack 16 34590109302750183455).toFinset = core410.toFinset))
  · exact colour406 sz lr (shape.trans (by decide : (unpack 16 32302491796613111839).toFinset = core406.toFinset))
  · exact colour414 sz lr (shape.trans (by decide : (unpack 16 29996930319877472287).toFinset = core414.toFinset))
  · exact colour401 sz lr (shape.trans (by decide : (unpack 16 32302491789685489695).toFinset = core401.toFinset))
  · exact colour417 sz lr (shape.trans (by decide : (unpack 16 32293484040674885663).toFinset = core417.toFinset))
  · exact colour409 sz lr (shape.trans (by decide : (unpack 16 34590109302749954079).toFinset = core409.toFinset))
  · exact colour405 sz lr (shape.trans (by decide : (unpack 16 32302491789693812767).toFinset = core405.toFinset))
  · exact colour413 sz lr (shape.trans (by decide : (unpack 16 29996930319873507359).toFinset = core413.toFinset))
  · exact colour403 sz lr (shape.trans (by decide : (unpack 16 32302491789691781151).toFinset = core403.toFinset))
  · exact colour411 sz lr (shape.trans (by decide : (unpack 16 34590109302750740511).toFinset = core411.toFinset))
  · exact colour407 sz lr (shape.trans (by decide : (unpack 16 34590109302746021919).toFinset = core407.toFinset))
  · exact colour415 sz lr (shape.trans (by decide : (unpack 16 29996930319879274527).toFinset = core415.toFinset))

end EFLMixedLong
