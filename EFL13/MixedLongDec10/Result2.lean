module
public import EFL13.MixedLongDec10.Bridge
public import EFL13.MixedLongDec10.Cover
public import EFL13.MixedLongDec10.Row2_0
public import EFL13.MixedLongDec10.Row2_1
public import EFL13.MixedLongDec10.Row2_2
public import EFL13.MixedLongDec10.Row2_3
public import EFL13.MixedLongDec10.Row2_4
public import EFL13.MixedLongDec10.Row2_5
public import EFL13.MixedLongDec10.Row2_6
@[expose] public section

namespace EFLMixedLong
open EFLOuter
open EFL13Geometry EFL13Completion
theorem oneFive2 {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (five : count Q 5 = 1) (quads : count Q 4 = 2) : Colorable Q := by
  apply from_rows size lin (long_counts cap five quads) (by decide) tables root
  · intro i h
    change i < 3 at h
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact EFLOuter.O55_50_2_2_1_0.k0_0
    · exact EFLOuter.O55_50_2_2_1_0.k1_0
    · exact levels3 2 (by decide)
  · intro c hc R sz lr shape
    change (((c = 482149990431 ∨ c = 257699880991) ∨ (c = 482117484575 ∨ c = 483191685151)) ∨ ((c = 421995347999 ∨ c = 485372198943) ∨ c = 122408411167)) at hc
    rcases hc with (((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | rfl))
    · exact colour200 sz lr (shape.trans (by decide : (unpack 16 482149990431).toFinset = core200.toFinset))
    · exact colour201 sz lr (shape.trans (by decide : (unpack 16 257699880991).toFinset = core201.toFinset))
    · exact colour202 sz lr (shape.trans (by decide : (unpack 16 482117484575).toFinset = core202.toFinset))
    · exact colour203 sz lr (shape.trans (by decide : (unpack 16 483191685151).toFinset = core203.toFinset))
    · exact colour204 sz lr (shape.trans (by decide : (unpack 16 421995347999).toFinset = core204.toFinset))
    · exact colour205 sz lr (shape.trans (by decide : (unpack 16 485372198943).toFinset = core205.toFinset))
    · exact colour206 sz lr (shape.trans (by decide : (unpack 16 122408411167).toFinset = core206.toFinset))

end EFLMixedLong
