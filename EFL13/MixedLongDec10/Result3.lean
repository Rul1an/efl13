module
public import EFL13.MixedLongDec10.Bridge
public import EFL13.MixedLongDec10.Cover
public import EFL13.MixedLongDec10.Row3_0
public import EFL13.MixedLongDec10.Row3_1
public import EFL13.MixedLongDec10.Row3_2
public import EFL13.MixedLongDec10.Row3_3
public import EFL13.MixedLongDec10.Row3_4
public import EFL13.MixedLongDec10.Row3_5
public import EFL13.MixedLongDec10.Row3_6
public import EFL13.MixedLongDec10.Row3_7
public import EFL13.MixedLongDec10.Row3_8
public import EFL13.MixedLongDec10.Row3_9
public import EFL13.MixedLongDec10.Row3_10
public import EFL13.MixedLongDec10.Row3_11
@[expose] public section

namespace EFLMixedLong
open EFLOuter
open EFL13Geometry EFL13Completion
theorem oneFive3 {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (five : count Q 5 = 1) (quads : count Q 4 = 3) : Colorable Q := by
  apply from_rows size lin (long_counts cap five quads) (by decide) tables root levels3
  intro c hc R sz lr shape
  change ((((c = 3943175267295263 ∨ c = 3942075672043551) ∨ c = 4222425435480095) ∨ ((c = 3661734658187295 ∨ c = 4222425466937375) ∨ c = 4222425450160159)) ∨ (((c = 4222425451995167 ∨ c = 3800268693315615) ∨ c = 3943175250780191) ∨ ((c = 3942075688558623 ∨ c = 4222425383051295) ∨ c = 3943175284072479))) at hc
  rcases hc with ((((rfl | rfl) | rfl) | ((rfl | rfl) | rfl)) | (((rfl | rfl) | rfl) | ((rfl | rfl) | rfl)))
  · exact colour300 sz lr (shape.trans (by decide : (unpack 16 3943175267295263).toFinset = core300.toFinset))
  · exact colour308 sz lr (shape.trans (by decide : (unpack 16 3942075672043551).toFinset = core308.toFinset))
  · exact colour304 sz lr (shape.trans (by decide : (unpack 16 4222425435480095).toFinset = core304.toFinset))
  · exact colour302 sz lr (shape.trans (by decide : (unpack 16 3661734658187295).toFinset = core302.toFinset))
  · exact colour310 sz lr (shape.trans (by decide : (unpack 16 4222425466937375).toFinset = core310.toFinset))
  · exact colour306 sz lr (shape.trans (by decide : (unpack 16 4222425450160159).toFinset = core306.toFinset))
  · exact colour301 sz lr (shape.trans (by decide : (unpack 16 4222425451995167).toFinset = core301.toFinset))
  · exact colour309 sz lr (shape.trans (by decide : (unpack 16 3800268693315615).toFinset = core309.toFinset))
  · exact colour305 sz lr (shape.trans (by decide : (unpack 16 3943175250780191).toFinset = core305.toFinset))
  · exact colour303 sz lr (shape.trans (by decide : (unpack 16 3942075688558623).toFinset = core303.toFinset))
  · exact colour311 sz lr (shape.trans (by decide : (unpack 16 4222425383051295).toFinset = core311.toFinset))
  · exact colour307 sz lr (shape.trans (by decide : (unpack 16 3943175284072479).toFinset = core307.toFinset))

end EFLMixedLong
